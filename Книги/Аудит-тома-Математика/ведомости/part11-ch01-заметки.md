# Глава XI.1 «Поле как роль-расширение; степень как ярус» — заметки к ведомости (23.11.2026)

Ведомость: `part11-ch01.json` — 54 ручные записи + 16 автоматических (простые упоминания имён, файлов и
модулей); `merge --dry` проходит без замечаний, список «без сверки» пуст. Вердикты ручных записей: ok — 37,
mismatch-statement — 17 (с автоматическими: ok — 53). Расхождений цены, имён без объявления и неверных чисел нет.
Поле `line` всех 54 записей сверено со строкой начала цитаты (`check-lines.cjs`): расхождений нет.

17 записей с расхождением относятся к трём местам: расхождение 1 (степень и закон башни) — 10 записей;
расхождение 2 (каркас `Field`) — 6; расхождение 3 (алгебраическое замыкание) — 1.

Глава называет тринадцать файлов. Целиком прочитаны все двенадцать файлов каталога `src/algebra/` и четыре
опорных:

| файл | строк | `Qed` (счёт) | шапка |
|---|---|---|---|
| `algebra/GaloisQ23.v` | 200 | 26 | 26 |
| `algebra/GaloisDegreeQ23.v` | 71 | 7 | 8 |
| `algebra/IndependenceQ23.v` | 57 | 3 | 3 |
| `algebra/SplittingFieldQ23.v` | 87 | 11 | 11 |
| `algebra/FiniteFieldFp.v` | 77 | 6 | 7 |
| `algebra/RationalRootTest.v` | 83 | 6 | 7 |
| `algebra/SolvableGroup.v` | 284 | 18 (и 2 `Defined`) | 18 |
| `algebra/AlgebraicClosureProcess.v` | 161 | 14 | 14 |
| `algebra/FieldExtension.v` | 187 | 20 | 20 |
| `algebra/GaloisCorrespondence.v` | 189 | 21 | 21 |
| `algebra/GaloisGroup.v` | 202 | 18 | 18 |
| `algebra/QuinticUnsolvable.v` | 160 | 6 | 7 |
| `stdlib/RingField.v` | 379 | 20 | 20 |
| `stdlib/GroupTheory.v` | 440 | 22 | 22 |
| `stdlib/CliffordField.v` | 191 | 7 | 7 |
| `analysis/Sqrt2Irrational.v` | 238 | 14 | 14 |

По утверждениям названных теорем прочитаны `analysis/Sqrt3Irrational.v`, `stdlib/GeneralSqrt.v`,
`foundation/MonicRationalRoot.v`, `SchroederBernstein_ERR.v`. Числа страницы (26, 18 и 14 `Qed` в сносках 2–4)
верны.

Что снято с компилятора:

- `Print Assumptions` всех 367 объявлений (`Theorem`, `Lemma`, `Corollary`, `Definition`, `Fixpoint`, `Example`,
  `Record`, `Inductive`) восемнадцати файлов — двенадцати файлов `src/algebra` (256 объявлений) и шести опорных
  (`RingField`, `GroupTheory`, `CliffordField`, `Sqrt2Irrational`, `Sqrt3Irrational`, `GeneralSqrt`; 111
  объявлений) — пробный файл `PA.v`, вывод `PA.out`: все 367 — «Closed under the global context». Строк `Axiom`,
  `Parameter`, `Admitted` в этих файлах нет; библиотека `Reals` не подключается;
- `Print Assumptions Schroeder_Bernstein` (`src/SchroederBernstein_ERR.v:497`): `Classical_Prop.classic` и
  `ToS_Axioms.L4_witness` — слова сноски 1 о Части X верны;
- исходники восемнадцати файлов и `SchroederBernstein_ERR.v` в репозитории и в собранной копии совпадают (`cmp`).

Блоков кода в главе нет (инструмент: «БЛОКИ КОДА: объявлений 0»). Строчный фрагмент сноски 6
`Record E := mkE {c0 c1 c2 c3}` сокращает объявление `Record E := mkE { c0 : Q; c1 : Q; c2 : Q; c3 : Q }`
(`GaloisQ23.v:28`): опущены типы полей.

Пробные файлы лежат в `C:/Users/abary/tos-audit-build/_part11/ch01/`:

- `status.txt` — вывод `tom-status.cjs chapter 11/01`;
- `PA.v`, `PA.out` — см. выше;
- `Check.v`, `Check.out` — пробные доказательства, разделы 0–8 по местам главы. Собирается (около 45 секунд):
  62 `Qed`; все 35 утверждений, для которых снят `Print Assumptions`, — «Closed under the global context».
  В файле нет `Axiom`, `Parameter`, `Admitted`, библиотеки `Reals`, функциональной экстенсиональности;
- `check-lines.cjs` — сверка строк цитат ведомости; `merge-dry.txt` — вывод `merge --dry`.

В `src` и в собранной копии ничего не менялось; база связей не менялась (`merge` запускался только с `--dry`).

## Что проверить не удалось

- Главы 11.2–11.6 по содержанию не сверялись — это предмет их ведомостей. По отсылкам к ним (стр. 42–44,
  141–145, 211–218; сноски 2–4) проверено то, что названо в самой Главе 11.1: существование объявлений, их
  утверждения, цена и числа.
- Пример к теореме `perfect_nontrivial_not_solvable` в формализации не найден: единственный экземпляр записи
  `GroupStr` — `boolGroup` (ℤ/2, абелева, разрешима; `SolvableGroup.v:270`). Посылка теоремы выполнима в
  математике (наименьшая совершенная нетривиальная группа — $A_5$, 60 элементов); построить её экземпляром
  `GroupStr` в пробном файле не пробовалось. Страница называет это посылкой сама (стр. 48–49).
- Общий закон башни (для произвольных расширений и для произвольных двухэтажных квадратичных башен над записью
  `Field`) в пробном файле не доказывался: доказано утверждение о базисах для одной башни
  $ℚ\subsetℚ[\sqrt2]\subsetℚ[\sqrt2,\sqrt3]$.
- К расхождению 3: настоящая (из полей) бесконечная башня с доказанным «нет максимальной ступени» в пробном
  файле не строилась; сказано, что для этого нужно. Третья ступень ($\sqrt5\notinℚ[\sqrt2,\sqrt3]$) не
  доказывалась.
- Слова стр. 83–87 о конечном порядке $i$ и $\omega$ и о том, что $\sqrt2$ не корень из единицы, файла не
  называют; найдена лемма `gi_order4` (`src/stdlib/CliffordCeiling.v:94`, $i^4=1$); утверждений об $\omega^3=1$ в
  модели пар и о бесконечном порядке $\sqrt2$ поиском по именам не найдено. Страница формализованными их не
  называет.
- Английская страница и LaTeX-исходник главы не смотрелись.

Всё остальное проверено по исходнику и компилятору.

## Расхождение 1. Степень $4$ и закон башни: в формализации это равенства чисел, выписанных в определениях (стр. 124–131, 147–149, 186–187, 195–196, 206–208; сноски 9 и 10, стр. 235–236)

**Было:**

> (124–131) Ярусы складываются по закону башни. Для $ℚ[\sqrt2,\sqrt3]$ ожидаемый ярус $4$ подтверждается
> *двумя независимыми слоями*. Первый — *невырожденная башня* $2\cdot2$: каждый этаж есть честное расширение
> степени $2$ (см. ниже). Второй — *четыре явных автоморфизма* (…), попарно различных по действию на сурды, так
> что группа симметрий четырёхэлементна (группа Клейна $V_4$). В формализации это оформлено как *совпадение*
> размерности базиса с порядком группы: $[ℚ[\sqrt2,\sqrt3]:ℚ]=|\Gal|=4$.[^9]
>
> (147–149) *Степень — ярус роли-расширения: $[ℚ[\sqrt2]:ℚ]=2$, $[ℚ[\sqrt2,\sqrt3]:ℚ]=4$ (доказано: четыре
> автоморфизма${}={}$порядок группы; башня $2\cdot2$). Ярус подлинен, потому что $\sqrt3\notinℚ[\sqrt2]$ — башня
> невырождена.*
>
> (186–187) Степень — ярус с доказанным законом башни ($[ℚ[\sqrt2,\sqrt3]:ℚ]=4$).
>
> (195–196) Общий закон башни для произвольных расширений не доказан — только для конкретных квадратичных
> семейств.
>
> (206–208) Башня $ℚ\subsetneqℚ[\sqrt2]\subsetneqℚ[\sqrt2,\sqrt3]$ невырождена, степень $4$ доказана через
> четыре автоморфизма и независимость $\sqrt3$ от $ℚ[\sqrt2]$, …
>
> (сноска 9) `GaloisDegreeQ23.v`: `galois_group_four_distinct` (четыре автоморфизма попарно различны),
> `ext_degree`${}={}$`galois_order`${}=4$, закон башни `tower_law`: $2\cdot2=4$. Степень $4$ здесь — размерность
> формальной модели (…), совпадающая с числом автоморфизмов; её верность вещественному полю обеспечивает
> невырожденность башни (ниже).
>
> (сноска 10) … Вместе с `GaloisDegreeQ23.v` это делает степень $4$ подлинной, а не формальной размерностью.

**Проверка.** `src/algebra/GaloisDegreeQ23.v:62–71`:

```coq
Definition ext_degree       : nat := 4.   (* dim of basis {1,√2,√3,√6} *)
Definition galois_order      : nat := 4.   (* |V4| = 4 distinct automorphisms *)
Definition sub_degree_sqrt2  : nat := 2.   (* [Q[√2]:Q] *)
Definition rel_degree        : nat := 2.   (* [E:Q[√2]] *)

Theorem degree_equals_galois_order : ext_degree = galois_order.
Proof. reflexivity. Qed.

Theorem tower_law : (sub_degree_sqrt2 * rel_degree)%nat = ext_degree.
Proof. reflexivity. Qed.
```

`Print Assumptions tower_law`, `Print Assumptions degree_equals_galois_order`: Closed under the global context.

Четыре имени — числа, записанные в определениях; о том, что они значат, говорит только комментарий. С записью
`E`, с умножением `Emul` и с отображениями `a_sig`, `a_tau`, `a_st` они не связаны. Теорема
`degree_equals_galois_order` есть равенство $4=4$, теорема `tower_law` — равенство $2\cdot2=4$. Второй «закон
башни» формализации — `tower_law_concrete : (3 * 2 = 6)%nat` (`src/algebra/FieldExtension.v:166`) — устроен так
же; других утверждений о башнях расширений в `src` нет (поиск по `tower_law`, «tower law»).

Что о расширении $ℚ[\sqrt2,\sqrt3]$ в `src` доказано:

- всякий элемент есть $ℚ$-комбинация $1,\sqrt2,\sqrt3,\sqrt6$ — `generation` (`SplittingFieldQ23.v:77`);
- три отображения аддитивны, мультипликативны, неподвижны на $ℚ$, инволютивны (`GaloisQ23.v:70–110`);
- четыре отображения попарно различны — `galois_group_four_distinct` (`GaloisDegreeQ23.v:46`);
- $\sqrt3\notinℚ[\sqrt2]$ — `sqrt3_not_in_Qsqrt2` (`IndependenceQ23.v:34`).

Чего в `src` нет:

- что `E` — поле (в `E` нет делителей нуля, всякий ненулевой элемент обратим). Законы кольца для `Emul`
  (ассоциативность, коммутативность, дистрибутивность) тоже не записаны. Именно это утверждение и означает, что
  четырёхмерная модель верна вещественному полю; шапка `GaloisDegreeQ23.v` (стр. 14–20) называет его «the
  frontier, not re-proved here»;
- что $1,\sqrt2,\sqrt3,\sqrt6$ линейно независимы над $ℚ$ (в модели это видно из определения `Eeq`, но леммой
  не записано);
- что других автоморфизмов, кроме четырёх, нет (то есть что порядок группы равен четырём, а не «не меньше
  четырёх»);
- какого-либо утверждения о степенях этажей или о базисах этажей.

Что перечисленных в `GaloisDegreeQ23.v` теорем для вывода о степени недостаточно, показывает пример в пробном
файле (`Check.v`, раздел 8; всё — Closed under the global context). Взята та же запись `E` с правилами
$x^2=2$, $y^2=8$ (умножение `Tmul`; это $ℚ[x,y]/(x^2-2,\,y^2-8)$, вещественное поле $ℚ(\sqrt2,\sqrt8)=ℚ(\sqrt2)$
имеет степень $2$). Для неё:

- `Tmul_ring_laws` — умножение ассоциативно и коммутативно, $x\cdot x=2$, $y\cdot y=8$;
- `twin_same_automorphisms` — те же `a_sig`, `a_tau`, `a_st` мультипликативны; `galois_group_four_distinct` от
  умножения не зависит и верна дословно; равенства $4=4$ и $2\cdot2=4$ верны тоже;
- `twin_has_zero_divisors` — $(y-2x)(y+2x)=0$ при ненулевых сомножителях: это не поле;
- `twin_no_independence` — $(0+2x)^2=8$: независимости нет.

Отличает `E` от этой модели одна теорема — `sqrt3_not_in_Qsqrt2`; страница говорит это верно («Ярус подлинен,
потому что $\sqrt3\notinℚ[\sqrt2]$»). Но вывод «независимость $\Rightarrow$ модель есть поле степени $4$» в
формализации не проведён, а «степень» и «закон башни» записаны числами.

**В чём расхождение.** Слова «доказано», «доказанным законом башни», «оформлено как совпадение размерности
базиса с порядком группы» отнесены к равенствам $4=4$ и $2\cdot2=4$ между числами из определений; доказаны
попарная различность четырёх отображений и независимость $\sqrt3$, а степень, порядок группы и закон башни как
утверждения о записи `E` в формализации отсутствуют.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом и без изменения существующих файлов: новым
файлом (например, `src/algebra/FieldQ23.v`) поверх `GaloisQ23.v`, `GaloisDegreeQ23.v`, `IndependenceQ23.v`.
Набросок проверен целиком — `Check.v`, разделы 1–4; все утверждения — «Closed under the global context».

Шаг 1 — `E` есть поле. Норма $N(u)=u\,\sigma(u)\,\tau(u)\,\sigma\tau(u)\inℚ$, записанная через
$u\,\sigma(u)=p+q\sqrt3$:

```coq
Lemma nonsquare_form_zero : forall d : Q, (forall r : Q, ~ r * r == d) ->
  forall x y : Q, x * x == d * (y * y) -> x == 0 /\ y == 0.
Proof.
  intros d Hd x y H.
  destruct (Qeq_dec y 0) as [Hy | Hy].
  - split; [ | exact Hy ]. apply Qsq_zero. rewrite H, Hy. ring.
  - exfalso. apply (Hd (x / y)).
    assert (E1 : (x / y) * (x / y) == (x * x) / (y * y)) by (field; exact Hy).
    rewrite E1, H. field. exact Hy.
Qed.

Definition Np (u : E) : Q :=
  c0 u * c0 u - 2 * (c1 u * c1 u) + 3 * (c2 u * c2 u) - 6 * (c3 u * c3 u).
Definition Nq (u : E) : Q := 2 * (c0 u * c2 u) - 4 * (c1 u * c3 u).
Definition EN (u : E) : Q := Np u * Np u - 3 * (Nq u * Nq u).

Lemma EN_mul : forall u v, EN (Emul u v) == EN u * EN v.
Proof. intros [a b c d] [a' b' c' d']. unfold EN, Np, Nq, Emul; simpl. ring. Qed.

(* Норма обращается в нуль только на нуле: иррациональности sqrt2, sqrt3, sqrt6. *)
Lemma EN_zero : forall u : E, EN u == 0 -> Eeq u Ezero.
Proof.
  intros [a b c d] H. unfold EN, Np, Nq in H; cbn [c0 c1 c2 c3] in H.
  assert (Hpq : (a*a - 2*(b*b) + 3*(c*c) - 6*(d*d)) * (a*a - 2*(b*b) + 3*(c*c) - 6*(d*d))
                == 3 * ((2*(a*c) - 4*(b*d)) * (2*(a*c) - 4*(b*d)))) by lra.
  destruct (nonsquare_form_zero 3 no_rational_sqrt3 _ _ Hpq) as [Hp Hq].
  (* X + Y sqrt3 = (a + c sqrt3)(b - d sqrt3),  n = b^2 - 3 d^2 *)
  assert (HXY : (a*b - 3*(c*d)) * (b*c - a*d) == 0).
  { assert (Eid : 2 * ((a*b - 3*(c*d)) * (b*c - a*d))
                 == (2*(a*c) - 4*(b*d)) * (b*b + 3*(d*d))
                    - (a*a - 2*(b*b) + 3*(c*c) - 6*(d*d)) * (2*(b*d))) by ring.
    rewrite Hp, Hq in Eid. lra. }
  assert (HN : (a*b - 3*(c*d)) * (a*b - 3*(c*d)) + 3 * ((b*c - a*d) * (b*c - a*d))
               == 2 * ((b*b - 3*(d*d)) * (b*b - 3*(d*d)))).
  { assert (Eid : (a*b - 3*(c*d)) * (a*b - 3*(c*d)) + 3 * ((b*c - a*d) * (b*c - a*d))
                  - 2 * ((b*b - 3*(d*d)) * (b*b - 3*(d*d)))
                 == (a*a - 2*(b*b) + 3*(c*c) - 6*(d*d)) * (b*b + 3*(d*d))
                    - 3 * ((2*(a*c) - 4*(b*d)) * (2*(b*d)))) by ring.
    rewrite Hp, Hq in Eid. lra. }
  assert (Hn : b*b - 3*(d*d) == 0).
  { destruct (Qmult_integral _ _ HXY) as [HX | HY].
    - assert (H6 : (3*(b*c - a*d)) * (3*(b*c - a*d))
                   == 6 * ((b*b - 3*(d*d)) * (b*b - 3*(d*d)))).
      { rewrite HX in HN. lra. }
      destruct (nonsquare_form_zero 6 no_sq_6 _ _ H6) as [_ Hn]. exact Hn.
    - assert (H2 : (a*b - 3*(c*d)) * (a*b - 3*(c*d))
                   == 2 * ((b*b - 3*(d*d)) * (b*b - 3*(d*d)))).
      { rewrite HY in HN. lra. }
      destruct (nonsquare_form_zero 2 no_rational_sqrt2 _ _ H2) as [_ Hn]. exact Hn. }
  assert (Hbd : b == 0 /\ d == 0).
  { apply (nonsquare_form_zero 3 no_rational_sqrt3). lra. }
  destruct Hbd as [Hb Hd].
  assert (Hac : a * c == 0). { rewrite Hb in Hq. lra. }
  assert (Hp' : a*a + 3*(c*c) == 0). { rewrite Hb, Hd in Hp. lra. }
  assert (Ha : a == 0 /\ c == 0).
  { destruct (Qmult_integral _ _ Hac) as [Ha | Hc].
    - split; [ exact Ha | ]. apply Qsq_zero. rewrite Ha in Hp'. lra.
    - split; [ | exact Hc ]. apply Qsq_zero. rewrite Hc in Hp'. lra. }
  destruct Ha as [Ha Hc].
  unfold Eeq, Ezero, Eofq; simpl. repeat split; assumption.
Qed.

Theorem E_integral : forall u v, Eeq (Emul u v) Ezero -> Eeq u Ezero \/ Eeq v Ezero.
Proof.
  intros u v H.
  assert (HN : EN u * EN v == 0).
  { rewrite <- EN_mul. rewrite (EN_compat _ _ H). vm_compute. reflexivity. }
  destruct (Qmult_integral _ _ HN) as [Hu | Hv]; [ left | right ]; apply EN_zero; assumption.
Qed.

Definition Einv (u : E) : E :=
  Emul (a_sig u) (mkE (Np u / EN u) 0 (- Nq u / EN u) 0).

Theorem Einv_r : forall u, ~ Eeq u Ezero -> Eeq (Emul u (Einv u)) Eone.
Proof.
  intros u Hu.
  assert (HN : ~ EN u == 0) by (intro H; apply Hu, EN_zero, H).
  destruct u as [a b c d].
  unfold Einv, Eeq, Emul, a_sig, Eone, Eofq, EN, Np, Nq in *; simpl in *.
  repeat split; field; exact HN.
Qed.

Theorem E_is_field : forall u, ~ Eeq u Ezero -> exists v, Eeq (Emul u v) Eone.
```

(`Ezero := Eofq 0`, `Eone := Eofq 1`; `EN_compat`, `Qsq_zero` и экземпляры `Proper` для `Eadd`, `Emul` — в
`Check.v`.) В `EN_zero` работают те же три иррациональности, что стоят за `sqrt3_not_in_Qsqrt2`: так связь
«независимость $\Rightarrow$ поле» становится теоремой.

Шаг 2 — базисы и башня как утверждения об `E` (в модели они следуют из определения `Eeq`; смысл им даёт шаг 1):

```coq
Definition r6 : E := Emul r2 r3.
Definition combo4 (a b c d : Q) : E :=
  Eadd (Eofq a) (Eadd (Emul (Eofq b) r2) (Eadd (Emul (Eofq c) r3) (Emul (Eofq d) r6))).

Theorem E_basis_over_Q :
  (forall u : E, Eeq u (combo4 (c0 u) (c1 u) (c2 u) (c3 u))) /\
  (forall a b c d a' b' c' d' : Q,
     Eeq (combo4 a b c d) (combo4 a' b' c' d') ->
     a == a' /\ b == b' /\ c == c' /\ d == d').

Definition inK (u : E) : Prop := c2 u == 0 /\ c3 u == 0.      (* нижний этаж Q[sqrt2] *)

Theorem K_basis_over_Q :
  (forall u, inK u -> Eeq u (Eadd (Eofq (c0 u)) (Emul (Eofq (c1 u)) r2))) /\
  (forall a b a' b' : Q,
     Eeq (Eadd (Eofq a) (Emul (Eofq b) r2)) (Eadd (Eofq a') (Emul (Eofq b') r2)) ->
     a == a' /\ b == b').

Theorem E_basis_over_K :
  (forall u : E, exists A B : E, inK A /\ inK B /\ Eeq u (Eadd A (Emul B r3))) /\
  (forall A B A' B' : E, inK A -> inK B -> inK A' -> inK B' ->
     Eeq (Eadd A (Emul B r3)) (Eadd A' (Emul B' r3)) -> Eeq A A' /\ Eeq B B').

(* базис E над Q есть произведение базиса K над Q на базис E над K: 2 * 2 = 4 *)
Theorem tower_basis_Q23 :
  forall u : E,
    Eeq u (Eadd (Eadd (Emul (Eofq (c0 u)) (Emul Eone Eone)) (Emul (Eofq (c1 u)) (Emul r2 Eone)))
                (Eadd (Emul (Eofq (c2 u)) (Emul Eone r3)) (Emul (Eofq (c3 u)) (Emul r2 r3)))).
```

Шаг 3 — автоморфизмов ровно четыре:

```coq
Definition Q_alg_endo (f : E -> E) : Prop :=
  (forall u v, Eeq u v -> Eeq (f u) (f v)) /\
  (forall u v, Eeq (f (Eadd u v)) (Eadd (f u) (f v))) /\
  (forall u v, Eeq (f (Emul u v)) (Emul (f u) (f v))) /\
  (forall a, Eeq (f (Eofq a)) (Eofq a)).

(* в поле E уравнение x^2 = r^2 имеет только решения x = r и x = -r *)
Lemma sqrt_in_E_pm : forall x r : E,
  Eeq (Emul x x) (Emul r r) -> Eeq x r \/ Eeq x (Eneg r).
Proof.
  intros x r H.
  assert (Hprod : Eeq (Emul (Esub x r) (Eadd x r)) Ezero).
  { destruct x as [a b c d], r as [a' b' c' d'].
    unfold Eeq, Emul, Esub, Eadd, Eneg, Ezero, Eofq in *; simpl in *.
    destruct H as [H0 [H1 [H2 H3]]]. repeat split; lra. }
  destruct (E_integral _ _ Hprod) as [H1 | H1]; [ left | right ];
    destruct x as [a b c d], r as [a' b' c' d'];
    unfold Eeq, Esub, Eadd, Eneg, Ezero, Eofq in *; simpl in *;
    destruct H1 as [K0 [K1 [K2 K3]]]; repeat split; lra.
Qed.

Theorem galois_group_exactly_four : forall f, Q_alg_endo f ->
  (forall u, Eeq (f u) (a_id u)) \/ (forall u, Eeq (f u) (a_sig u)) \/
  (forall u, Eeq (f u) (a_tau u)) \/ (forall u, Eeq (f u) (a_st u)).
Proof.
  intros f [Hc [Ha [Hm Hb]]].
  assert (H2 : Eeq (Emul (f r2) (f r2)) (Emul r2 r2)).
  { rewrite <- Hm. transitivity (f (Eofq 2)).
    - apply Hc. unfold Eeq, Emul, r2, Eofq; simpl. repeat split; ring.
    - rewrite Hb. unfold Eeq, Emul, r2, Eofq; simpl. repeat split; ring. }
  assert (H3 : Eeq (Emul (f r3) (f r3)) (Emul r3 r3)).
  { rewrite <- Hm. transitivity (f (Eofq 3)).
    - apply Hc. unfold Eeq, Emul, r3, Eofq; simpl. repeat split; ring.
    - rewrite Hb. unfold Eeq, Emul, r3, Eofq; simpl. repeat split; ring. }
  assert (Hgen : forall u, Eeq (f u)
            (Eadd (Eofq (c0 u)) (Eadd (Emul (Eofq (c1 u)) (f r2))
               (Eadd (Emul (Eofq (c2 u)) (f r3)) (Emul (Eofq (c3 u)) (Emul (f r2) (f r3))))))).
  { intro u.
    transitivity (f (Eadd (Eofq (c0 u)) (Eadd (Emul (Eofq (c1 u)) r2)
               (Eadd (Emul (Eofq (c2 u)) r3) (Emul (Eofq (c3 u)) (Emul r2 r3)))))).
    - apply Hc. destruct u as [a b c d].
      unfold Eeq, Eadd, Emul, Eofq, r2, r3; simpl. repeat split; ring.
    - rewrite !Ha, !Hm, !Hb. reflexivity. }
  destruct (sqrt_in_E_pm _ _ H2) as [X2 | X2]; destruct (sqrt_in_E_pm _ _ H3) as [X3 | X3].
  - left. intro u. rewrite (Hgen u), X2, X3. destruct u as [a b c d].
    unfold Eeq, a_id, Eadd, Emul, Eofq, r2, r3; simpl. repeat split; ring.
  - right; right; left. intro u. rewrite (Hgen u), X2, X3. destruct u as [a b c d].
    unfold Eeq, a_tau, Eadd, Emul, Eneg, Eofq, r2, r3; simpl. repeat split; ring.
  - right; left. intro u. rewrite (Hgen u), X2, X3. destruct u as [a b c d].
    unfold Eeq, a_sig, Eadd, Emul, Eneg, Eofq, r2, r3; simpl. repeat split; ring.
  - right; right; right. intro u. rewrite (Hgen u), X2, X3. destruct u as [a b c d].
    unfold Eeq, a_st, Eadd, Emul, Eneg, Eofq, r2, r3; simpl. repeat split; ring.
Qed.
```

Сводная теорема `degree_and_galois_order_Q23` (`Check.v`) соединяет шесть членов: порождение; линейная
независимость; обратимость ненулевых; четыре отображения — гомоморфизмы $ℚ$-алгебры (`four_are_endo`); они
попарно различны (`galois_group_four_distinct`); других нет (`galois_group_exactly_four`). Полная таблица
умножения четырёх отображений — `V4_table`. `Print Assumptions degree_and_galois_order_Q23`: Closed under the
global context.

Общий закон башни (для произвольных расширений) этим не доказан — страница говорит это сама (стр. 195–196). После
дополнения слова страницы становятся верными при трёх поправках в отсылках:

Стр. 129–131:

> В формализации это оформлено как *совпадение* размерности базиса с порядком группы:
> $[ℚ[\sqrt2,\sqrt3]:ℚ]=|\Gal|=4$ (`degree_and_galois_order_Q23`).[^9]

Стр. 195–196:

> Общий закон башни для произвольных расширений не доказан — только для башни
> $ℚ\subsetℚ[\sqrt2]\subsetℚ[\sqrt2,\sqrt3]$.

Сноска 9:

> `GaloisDegreeQ23.v`: `galois_group_four_distinct` (четыре автоморфизма попарно различны). `FieldQ23.v`: базис
> $\{1,\sqrt2,\sqrt3,\sqrt6\}$ (`E_basis_over_Q`), других автоморфизмов нет (`galois_group_exactly_four`), закон
> башни для этой башни — базисы этажей `K_basis_over_Q`, `E_basis_over_K` и их произведение `tower_basis_Q23`:
> $2\cdot2=4$. Степень $4$ здесь — размерность формальной модели (свободный $ℚ$-модуль на базисе
> $\{1,\sqrt2,\sqrt3,\sqrt6\}$), совпадающая с числом автоморфизмов; её верность вещественному полю — модель есть
> поле, `E_is_field` — обеспечивает невырожденность башни (ниже).

Сноска 10 при этом верна без правки, если к ней добавить имя: «…(`E_is_field`)».

**(б) Поправить слова** (если формализацию не дополнять).

Стр. 124–131:

> Ярусы складываются по закону башни. Для $ℚ[\sqrt2,\sqrt3]$ ожидаемый ярус $4$ подтверждается *двумя
> независимыми слоями*. Первый — *невырожденная башня* $2\cdot2$: каждый этаж есть честное расширение степени $2$
> (см. ниже). Второй — *четыре явных автоморфизма* ($\mathrm{id}$; $\sigma:\sqrt2\mapsto-\sqrt2$;
> $\tau:\sqrt3\mapsto-\sqrt3$; их композиция $\sigma\tau$), попарно различных по действию на сурды, так что группа
> симметрий четырёхэлементна (группа Клейна $V_4$). В формализации доказаны оба слоя по отдельности —
> невырожденность второго этажа и попарная различность четырёх автоморфизмов; само *совпадение* размерности
> базиса с порядком группы, $[ℚ[\sqrt2,\sqrt3]:ℚ]=|\Gal|=4$, записано там равенством двух чисел и остаётся
> математическим чтением.[^9]

Стр. 147–149:

> *Степень — ярус роли-расширения: $[ℚ[\sqrt2]:ℚ]=2$, $[ℚ[\sqrt2,\sqrt3]:ℚ]=4$ (доказано: четыре автоморфизма
> попарно различны и $\sqrt3\notinℚ[\sqrt2]$; счёт «четыре автоморфизма${}={}$порядок группы; башня $2\cdot2$» —
> математическое чтение). Ярус подлинен, потому что $\sqrt3\notinℚ[\sqrt2]$ — башня невырождена.*

Стр. 186–187:

> Степень — ярус с законом башни ($[ℚ[\sqrt2,\sqrt3]:ℚ]=4$): доказаны его слагаемые — порождение четырьмя
> координатами, четыре различных автоморфизма, независимость.

Стр. 195–196:

> Закон башни как теорема о степенях не доказан ни для произвольных расширений, ни для конкретной башни: в
> формализации он записан равенством чисел $2\cdot2=4$.

Стр. 206–208:

> Башня $ℚ\subsetneqℚ[\sqrt2]\subsetneqℚ[\sqrt2,\sqrt3]$ невырождена, степень $4$ опирается на четыре
> автоморфизма и независимость $\sqrt3$ от $ℚ[\sqrt2]$ (оба факта доказаны; равенство степени четырём — их
> математическое чтение), …

Сноска 9:

> `GaloisDegreeQ23.v`: `galois_group_four_distinct` (четыре автоморфизма попарно различны). Имена `ext_degree`,
> `galois_order` и теорема `tower_law` в этом файле — числа $4$, $4$ и равенство $2\cdot2=4$, выписанные в
> определениях: с записью `E` и с автоморфизмами они не связаны. Степень $4$ здесь — размерность формальной
> модели (свободный $ℚ$-модуль на базисе $\{1,\sqrt2,\sqrt3,\sqrt6\}$; порождение — `generation`,
> `SplittingFieldQ23.v`), совпадающая с числом автоморфизмов; её верность вещественному полю обеспечивает
> невырожденность башни (ниже).

Сноска 10:

> `IndependenceQ23.v`: `sqrt3_not_in_Qsqrt2`, опираясь на иррациональность $\sqrt3$ и $\sqrt6$. В математическом
> чтении это делает степень $4$ подлинной, а не формальной размерностью; в формализации вывод «независимость
> $\Rightarrow$ четырёхмерная модель есть поле» не записан.

Места, которые при этом править не нужно: стр. 133–139 (независимость пересказана точно), стр. 177 (строка
таблицы называет закон башни правилом, о доказательстве не говорит), стр. 181–184.

## Расхождение 2. Каркас `Field`: конкретные расширения его экземплярами не объявлены; условия $0\neq1$ в записи нет (стр. 154–159, 163–165, 167–169, 188, 208–209; сноска 11, стр. 237)

**Было:**

> (154–159) Оно в ToS *есть* — как *каркас*: запись с операциями и доказанными аксиомами кольца и поля.[^11] Но
> роль этого каркаса в ToS иная, чем в классике. Классика *начинает* с абстрактного поля и спускается к примерам;
> ToS начинает с *конкретных степенно-ярусных расширений* и держит абстрактную запись как *подтверждающую
> рамку* — проверку, что конкретные $ℚ[\sqrt d ]$ и впрямь удовлетворяют аксиомам.
>
> (163–165) Каркас инстанцируется конкретными расширениями, а не наоборот; и именно потому, что конкретика
> конечна и вычислима, весь кластер обходится без аксиом.
>
> (167–169) *Абстрактная структура поля — роль-каркас (запись с аксиомами), подтверждающий конкретные расширения,
> а не первичный объект. Теория ведёт конкретикой ярусов; запись $\mathrm{Field}$ её удостоверяет.*
>
> (188) Абстрактное поле — подтверждающий каркас, а не источник.
>
> (208–209) … а абстрактная запись поля играет роль подтверждающего каркаса, не первоисточника.
>
> (сноска 11) `RingField.v`: `Record Ring` и `Record Field` с полным набором аксиом.

**Проверка.** `src/stdlib/RingField.v:54`:

```coq
Record Field := mkField {
  f_ring : Ring;
  f_inv : g_carrier (r_add_group f_ring) -> g_carrier (r_add_group f_ring);
  f_inv_compat : forall x x',
    g_eq (r_add_group f_ring) x x' ->
    g_eq (r_add_group f_ring) (f_inv x) (f_inv x');
  f_inv_r : forall x,
    ~ g_eq (r_add_group f_ring) x (g_id (r_add_group f_ring)) ->
    g_eq (r_add_group f_ring) (r_mul f_ring x (f_inv x)) (r_one f_ring);
}.
```

Экземпляры записей во всём `src` (поиск по `mkField`, `mkRing`, `mkGroup`, `f_ring`, `r_add_group`,
`g_carrier`): `Group` — `Z_add_group`, `Q_add_group` (`GroupTheory.v:380, :415`); `Ring` — `Z_ring`, `Q_ring`
(`RingField.v:238, :282`); `Field` — один `Q_field` (`RingField.v:314`), то есть само $ℚ$. Кроме `RingField.v`,
записи упоминает только `stdlib/MathExamples.v` (вычисления в `Z_ring`, `Q_ring`, `Q_field`).

Для конкретных расширений:

- пары $ℚ[\sqrt2]$ (`RQ`, `src/stdlib/CliffordField.v:77–85`): определены `radd`, `rmul`, `req`; законы кольца
  не доказаны, нормы и обратного нет; в файле семь лемм (`r2_is_sqrt2`, `i_not_in_Qsqrt2`, `mH_invol`, `gi_sq`,
  `no_gaussian_sqrt2`, `qsq_nonneg`, сводная);
- запись `E` (`GaloisQ23.v`): доказано, что `Eeq` — эквивалентность; законов кольца для `Eadd`, `Emul` и обратного
  нет (поиск по `src`).

Ни одно расширение $ℚ$ экземпляром `Ring` или `Field` не объявлено, и утверждения «$ℚ[\sqrt d]$ удовлетворяет
аксиомам поля» в формализации нет ни в каком виде.

О словах «с полным набором аксиом» (сноска 11): в записи `Field` нет условия $0\neq1$. Одноэлементная структура —
её экземпляр (`Check.v`, раздел 5; Closed under the global context):

```coq
Definition unit_field : Field :=
  mkField unit_ring (fun _ => tt) (fun _ _ _ => I) (fun _ _ => I).

Lemma Field_record_allows_one_eq_zero :
  exists F : Field,
    g_eq (r_add_group (f_ring F)) (r_one (f_ring F)) (g_id (r_add_group (f_ring F))).
Proof. exists unit_field. exact I. Qed.
```

Запись `Ring` — коммутативное кольцо с единицей (поле `r_mul_comm`); коммутативность сложения в записи `Group` не
требуется (она выводится из дистрибутивности и единицы).

**В чём расхождение.** Страница говорит, что запись поля подтверждает конкретные расширения и ими
инстанцируется; в формализации её единственный экземпляр — само $ℚ$, а для расширений не доказаны ни законы
кольца, ни обратимость.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом и без изменения существующих файлов: новым
файлом (например, `src/algebra/QuadraticExtensionField.v`). Набросок проверен — `Check.v`, раздел 5; все
утверждения — «Closed under the global context». Общая конструкция для всякого неквадрата $d$ — ровно те правила
и та норма, что выписаны на стр. 67–73:

```coq
Section QuadExt.
  Variable d : Q.
  Hypothesis Hd : forall r : Q, ~ r * r == d.

  Definition qd_eq (x y : Q * Q) : Prop := fst x == fst y /\ snd x == snd y.
  Definition qd_add (x y : Q * Q) : Q * Q := (fst x + fst y, snd x + snd y).
  Definition qd_neg (x : Q * Q) : Q * Q := (- fst x, - snd x).
  Definition qd_mul (x y : Q * Q) : Q * Q :=
    (fst x * fst y + d * (snd x * snd y), fst x * snd y + snd x * fst y).
  Definition qd_norm (x : Q * Q) : Q := fst x * fst x - d * (snd x * snd x).
  Definition qd_inv (x : Q * Q) : Q * Q := (fst x / qd_norm x, - snd x / qd_norm x).
  Definition qd_zero : Q * Q := (0, 0).
  Definition qd_one : Q * Q := (1, 0).

  (* … эквивалентность, согласованность, законы группы и кольца — ring … *)

  Lemma qd_norm_mul : forall x y, qd_norm (qd_mul x y) == qd_norm x * qd_norm y.
  Proof. intros [a b] [c e]. unfold qd_norm, qd_mul; simpl. ring. Qed.

  Lemma qd_norm_zero : forall x, qd_norm x == 0 -> qd_eq x qd_zero.
  Proof.
    intros [a b] H. unfold qd_norm in H; simpl in H.
    unfold qd_eq, qd_zero; simpl.
    apply (nonsquare_form_zero d Hd a b). lra.
  Qed.

  Lemma qd_inv_r : forall x, ~ qd_eq x qd_zero -> qd_eq (qd_mul x (qd_inv x)) qd_one.
  Proof.
    intros x Hx.
    assert (HN : ~ qd_norm x == 0) by (intro H; apply Hx, qd_norm_zero, H).
    destruct x as [a b]. unfold qd_eq, qd_mul, qd_inv, qd_one, qd_norm in *; simpl in *.
    split; field; exact HN.
  Qed.

  Definition QD_group : Group := mkGroup (Q * Q) qd_eq qd_add qd_zero qd_neg (* … *).
  Definition QD_ring : Ring := mkRing QD_group qd_mul qd_one (* … *).
  Definition QD_field : Field := mkField QD_ring qd_inv qd_inv_compat qd_inv_r.
End QuadExt.

Definition Qsqrt2_field : Field := QD_field 2 no_rational_sqrt2.
Definition Qsqrt3_field : Field := QD_field 3 no_rational_sqrt3.
Definition Qsqrt6_field : Field := QD_field 6 no_sq_6.
Definition Qi_field     : Field := QD_field (-(1)) no_sq_neg1.

(* экземпляр Qsqrt2_field есть та самая модель пар из CliffordField.v *)
Lemma Qsqrt2_field_is_RQ :
  (forall x y, r_mul (f_ring Qsqrt2_field) x y = CliffordField.rmul x y) /\
  (forall x y, g_op (r_add_group (f_ring Qsqrt2_field)) x y = CliffordField.radd x y) /\
  (forall x y, g_eq (r_add_group (f_ring Qsqrt2_field)) x y <-> CliffordField.req x y).

(* E = Q[sqrt2, sqrt3] как экземпляр записи Field (обратный — Einv из расхождения 1) *)
Definition E_group : Group := mkGroup E Eeq Eadd Ezero Eneg (* … *).
Definition E_ring  : Ring  := mkRing E_group Emul Eone (* … *).
Definition E_field : Field := mkField E_ring Einv Einv_compat Einv_r.
```

Полный текст (все леммы эквивалентности, согласованности и законов) — `Check.v:372–531`. Условие $0\neq1$ в
существующую запись лучше не вносить (файл трогать не нужно); для построенных экземпляров оно доказано отдельно
(`built_fields_nontrivial`). После такого дополнения слова стр. 154–169, 188, 208–209 верны без правки; в сноске
11 достаточно назвать экземпляры и снять слова «с полным набором»:

> `RingField.v`: `Record Ring` и `Record Field` с аксиомами кольца и поля (условия $0\neq1$ в записи нет — оно
> доказано для каждого экземпляра). Экземпляры — $ℚ$ (`Q_field`), $ℚ[\sqrt d]$ для неквадрата $d$ (`QD_field`),
> $ℚ[\sqrt2,\sqrt3]$ (`E_field`). Аналогично `GroupTheory.v`: `Record Group` (см. также движок разрешимости главы
> 11.5, где абстрактная группа — запись `GroupStr` — используется по-настоящему).

**(б) Поправить слова** (если формализацию не дополнять).

Стр. 154–159:

> Оно в ToS *есть* — как *каркас*: запись с операциями и аксиомами кольца и поля, доказанными для $ℤ$ (кольцо) и
> для $ℚ$ (кольцо и поле).[^11] Но роль этого каркаса в ToS иная, чем в классике. Классика *начинает* с
> абстрактного поля и спускается к примерам; ToS начинает с *конкретных степенно-ярусных расширений* и держит
> абстрактную запись как *подтверждающую рамку*; проверка, что конкретные $ℚ[\sqrt d ]$ и впрямь удовлетворяют
> её аксиомам, в формализации ещё не проведена — экземпляром записи пока служит само $ℚ$.

Стр. 163–165:

> Каркас предназначен инстанцироваться конкретными расширениями, а не наоборот (пока его экземпляры — $ℤ$ и
> $ℚ$); и именно потому, что конкретика конечна и вычислима, весь кластер обходится без аксиом.

Стр. 167–169:

> *Абстрактная структура поля — роль-каркас (запись с аксиомами), призванный подтверждать конкретные расширения,
> а не первичный объект. Теория ведёт конкретикой ярусов; запись $\mathrm{Field}$ пока удостоверяет само $ℚ$.*

Стр. 188:

> Абстрактное поле — каркас для подтверждения, а не источник (его экземпляр пока — само $ℚ$).

Стр. 208–209:

> … а абстрактная запись поля задумана как подтверждающий каркас, не первоисточник. Всё — без аксиом.

Сноска 11:

> `RingField.v`: `Record Ring` (коммутативное кольцо с единицей) и `Record Field` (кольцо с обратным для
> ненулевых; условия $0\neq1$ в записи нет); экземпляры — $ℤ$ и $ℚ$. Аналогично `GroupTheory.v`: `Record Group`
> (см. также движок разрешимости главы 11.5, где абстрактная группа — своя запись `GroupStr` — используется
> по-настоящему).

Цена на стр. 165 и 209 («без аксиом») названа верно и правки не требует.

## Расхождение 3. «Башня конечных расширений без максимальной ступени»: в записи `AlgTower` полей нет, `no_maximal_rung` повторяет её условие (стр. 44; сноска 4, стр. 230)

**Было:**

> (44) алгебраическое замыкание $ℚ$ оказывается *не стеной, а процессом* — восходящей башней конечных
> расширений, у которой нет максимальной ступени (глава 11.6).[^4]
>
> (сноска 4) `AlgebraicClosureProcess.v` (14 Qed, 0 аксиом): `no_maximal_rung`, `germ_finitely_sited`.

**Проверка.** `src/algebra/AlgebraicClosureProcess.v:52–93`:

```coq
Record AlgTower : Type := {
  carrier    : nat -> Type;
  cdim       : nat -> nat;
  cemb       : forall n, carrier n -> carrier (S n);
  cemb_inj   : forall n (x y : carrier n), cemb n x = cemb n y -> x = y;
  cdim_grows : forall n, cdim n < cdim (S n)
}.

Theorem no_maximal_rung : forall (T : AlgTower) n, exists m, cdim T n < cdim T m.
Proof. intros T n. exists (S n). apply cdim_grows. Qed.

Definition Germ (T : AlgTower) : Type := { n : nat & carrier T n }.

Theorem germ_finitely_sited : forall (T : AlgTower) (g : Germ T),
  exists n (x : carrier T n), g = germ_of T n x.
Proof. intros T [n x]. exists n. exists x. reflexivity. Qed.
```

`Print Assumptions` обеих теорем: Closed under the global context. Число `Qed` (14) и цена в сноске 4 верны.

- В записи `AlgTower` нет ни поля, ни операций, ни многочленов, ни корней; `cdim` — произвольная строго
  возрастающая последовательность чисел, с типами `carrier n` ничем не связанная.
- `no_maximal_rung` есть поле записи `cdim_grows` с подставленным свидетелем `S n`.
- `germ_finitely_sited` верна по определению `Germ` (пара «номер ступени, элемент»).
- Пример `multiquadratic` (`:149`): `carrier := fun _ => list Q` — на каждой ступени один и тот же тип всех
  списков, `cdim n := 2 ^ n`, вложение — дописывание нулей. Умножения нет. Список длины 3 лежит в «ступени
  размерности 1» (`Check.v`, `multiquadratic_rung0_has_long_list`).
- Запись допускает «башню», все ступени которой — одна точка, а «размерности» $0,1,2,\dots$ (`Check.v`,
  раздел 7; Closed under the global context):

```coq
Definition point_tower : AlgebraicClosureProcess.AlgTower :=
  AlgebraicClosureProcess.Build_AlgTower
    (fun _ => unit) (fun n => n) (fun _ x => x)
    (fun _ x y H => H) (fun n => Nat.lt_succ_diag_r n).

Lemma no_maximal_rung_on_points : forall n : nat,
  exists m : nat, (AlgebraicClosureProcess.cdim point_tower n
                   < AlgebraicClosureProcess.cdim point_tower m)%nat.
Proof. exact (AlgebraicClosureProcess.no_maximal_rung point_tower). Qed.
```

**В чём расхождение.** Названные теоремы говорят о записи из типов и возрастающих чисел и следуют из её
определения; о расширениях $ℚ$, о корнях многочленов и об алгебраическом замыкании они ничего не утверждают.

**(а) Довести формализацию до слов главы.** Подробно это предмет Главы 11.6; здесь — что доводится честно.

- Первые две ступени настоящей башни полей уже доказаны: `no_rational_sqrt2` ($x^2-2$ не имеет корня в $ℚ$) и
  `sqrt3_not_in_Qsqrt2` ($x^2-3$ не имеет корня в $ℚ[\sqrt2]$); что обе ступени — поля, дают экземпляры
  `Qsqrt2_field` и `E_field` (расхождение 2). Это можно свести в теорему «ни $ℚ$, ни $ℚ[\sqrt2]$ не замкнуты:
  в каждом есть многочлен без корня, получающий корень на следующей ступени» (`r2_is_sqrt2`, `pos3_root`).
- Третья ступень ($x^2-5$ не имеет корня в $ℚ[\sqrt2,\sqrt3]$) доводится тем же способом, что `EN_zero`:
  нужны иррациональности $\sqrt5,\sqrt{10},\sqrt{15},\sqrt{30}$ (общая теорема `not_perfect_square_irrational`,
  `stdlib/GeneralSqrt.v`, их даёт). В пробном файле не доказывалась.
- Утверждение «нет максимальной ступени» для бесконечной башни полей требует общей теоремы: у всякого поля
  ступени $n$ есть многочлен без корня (для мультиквадратичной башни — независимость $\sqrt{p_{n+1}}$ от
  $\sqrt{p_1},\dots,\sqrt{p_n}$ при всех $n$). В формализации её нет; несколькими попытками она не доводится.
  Без неё слова «у которой нет максимальной ступени» остаются математическим чтением.

**(б) Поправить слова.**

Стр. 44:

> алгебраическое замыкание $ℚ$ оказывается *не стеной, а процессом* — восходящей башней конечных расширений, у
> которой нет максимальной ступени (глава 11.6); в формализации записана схема такой башни — ступени, вложения,
> строго растущие размерности, — а не сама башня полей.[^4]

Сноска 4:

> `AlgebraicClosureProcess.v` (14 Qed, 0 аксиом): запись `AlgTower` — типы-ступени, вложения и строго растущая
> последовательность чисел-размерностей; `no_maximal_rung` повторяет её условие роста, `germ_finitely_sited`
> верна по определению копредела как пары «номер ступени, элемент». Полей, многочленов и корней в файле нет.

## Сомнительные места (расхождением не являются)

1. **Стр. 42, сноска 2 — «настоящее соответствие Галуа».** Каждое из перечисленного в `GaloisQ23.v` есть;
   таблица соответствия стоит комментарием (`:168–176`), подгруппы и подполя объектами не объявлены,
   `correspondence_inclusion_reversing` (`:187`) имеет вид $A\land B\land C\Rightarrow A\land C$ для одной пары.
   Что автоморфизмов нет других и что промежуточных полей нет других, в файле не доказано. Страница оговаривает
   это словами «полная биекция — её математическое чтение» — вердикт `ok`. Первое доказано в `Check.v`
   (`galois_group_exactly_four`); подробно — ведомость Главы 11.5.
2. **Стр. 43, 46–49 — движок разрешимости.** Посылка в `.v` — совершенность произвольной записи `GroupStr`
   (`Perfect`), а не простота $A_5$; группы $A_5$ и многочлена в утверждениях `SolvableGroup.v` нет. Примера
   совершенной нетривиальной группы в формализации нет. Страница называет это посылкой.
3. **Стр. 67–70 — формула умножения пар.** В записи $(a,b)\cdot(c,d) = (ac+bd d,\;ad+bc)$ буква $d$ обозначает и
   вторую координату второй пары, и подкоренное число. В `.v` для $d=2$: `rmul z w := (fst z * fst w + 2 *
   (snd z * snd w), fst z * snd w + snd z * fst w)` (`CliffordField.v:79`).
4. **Стр. 72–73 и 181–183 — норма и обратный.** Нормы $a^2-db^2$ и обратного для пар в названных файлах нет;
   страница формализованными их не называет. В `Check.v` они определены (`qd_norm`, `qd_inv`), норма
   мультипликативна (`qd_norm_mul`) — см. расхождение 2.
5. **Стр. 61–65, сноска 5 — «на парах правилами».** Формулы даны для произвольного $d$; в `CliffordField.v` —
   случай $d=2$ (`radd`, `rmul`) и умножение для $ℚ[i]$ (`gmul`; сложения для $ℚ[i]$ в файле нет). `RQ` и `GQ`
   — тип пар `(Q * Q)`, не `Record`. Сноска относит формализацию к этим двум случаям.
6. **Стр. 126–129 — «группа симметрий четырёхэлементна».** Доказано, что четыре отображения попарно различны;
   что это все автоморфизмы — нет (см. расхождение 1, шаг 3). Группа из четырёх названных отображений
   четырёхэлементна. В `GaloisQ23.v` из таблицы умножения записаны три инволюции и $\sigma\tau=\tau\sigma$;
   остальные четыре произведения — `Check.v`, `V4_table`.
7. **Стр. 141–145 — удвоение куба и трисекция.** «Ярус $3$ … недостижимый квадратичной башней» — отсылка
   вперёд, о формализации здесь ничего не сказано. Недостижимость требует закона башни для произвольной
   квадратичной башни, которого в формализации нет (стр. 195–196 это называют); предмет Главы 11.3.
8. **Стр. 211–212 — «рациональный корневой тест в общем виде».** В `RationalRootTest.v` — форма для чистой
   степени $x^n=m$ при всяком $n$; для произвольного приведённого целочисленного многочлена —
   `rational_root_monic_is_integer` (`src/foundation/MonicRationalRoot.v:76`). Теста для неприведённого
   многочлена в `src` нет. Предмет Главы 11.2.
9. **Стр. 215–216 — «конечные поля $\mathbb{F}_p$».** В `FiniteFieldFp.v` — $p=5$ и $p=7$ (таблицы обратных,
   малая теорема Ферма перебором); шапка файла называет общую теорему следующим шагом. Здесь это название
   темы Главы 11.4.
10. **Сноска 6 — «свободный $ℚ$-модуль».** Верно по построению (четыре рациональные координаты); аксиомы
    модуля и линейная независимость базиса леммами не записаны (`Check.v`, `E_basis_over_Q`).
11. **Сноска 7 — `poly_degree`.** Определена как длина списка без единицы: нулевые старшие коэффициенты не
    отбрасываются. Для `[-2;0;1]` на результат не влияет.
12. **Сноска 11 — «абстрактная группа используется по-настоящему».** Движок разрешимости пользуется своей
    записью `GroupStr` (`SolvableGroup.v:40`, равенство Лейбница), а не `Record Group` из `GroupTheory.v`;
    `GroupTheory.v` он не подключает (раздел файла назван `Section GroupTheory`).
13. **Сноска 4 — «14 Qed».** В счёт входят три `Example` (`rung0_dim`, `rung1_dim`, `rung2_dim`).
14. **Сноски 7–8 — минимальность $x^2-2$.** Понятий «минимальный многочлен» и «неприводимость» в формализации
    нет; страница это оговаривает. В `Check.v` доказаны `sqrt2_poly_no_rational_root` (у `sqrt2_poly` нет
    рационального корня) и `x2_minus_2_not_product_of_linear` ($x^2-2$ не есть произведение двух линейных
    многочленов над $ℚ$) — оба «Closed under the global context».

## Вне главы (исходники)

1. **Шапки `STATUS`.** `GaloisDegreeQ23.v` — «8 Qed» (в файле 7); `FiniteFieldFp.v` — «7» (6);
   `RationalRootTest.v` — «7» (6); `QuinticUnsolvable.v` — «7» (6). В `CLAUDE.md` для Части XI стоит «8 files,
   94 Qed» — это сумма шапок; действительный счёт восьми файлов — 91.
2. **Два объявления `degree_equals_galois_order`** с разными утверждениями: `GaloisDegreeQ23.v:67`
   (`ext_degree = galois_order`) и `SplittingFieldQ23.v:86` (`basis_dimension = 4%nat`, где
   `basis_dimension := 4`). Оба — равенства чисел из определений.
3. **`GaloisCorrespondence.v`.** `Definition is_abelian_group (order : nat) (subgroup_count : nat) : Prop :=
   True` (`:103`) — определение, не зависящее от аргументов; `a5_is_simple`, `s5_not_solvable`,
   `quintic_not_solvable_by_radicals`, `correspondence_biquadratic` — равенства чисел и флагов, выписанных в
   определениях. Глава этот файл не называет (на стр. 42 такие утверждения названы «счётчиками»), но в «более
   широкий алгебраический кластер» сноски 1 он входит.
4. **Комментарий `AlgebraicClosureProcess.v:156–158`** («the low rungs are exactly the concrete fields already
   built … dim 4 = Q[√2,√3] = GaloisQ23.E») говорит больше, чем объявлено: носитель каждой ступени примера —
   `list Q`, с записью `E` он не связан.
5. **Шапки двух файлов расходятся между собой.** `GaloisDegreeQ23.v` (стр. 14–20): верность модели
   вещественному полю — «the frontier, not re-proved here»; `IndependenceQ23.v` (стр. 16–17): «this makes the
   degree-4 claim genuine». Теоремы, соединяющей два файла, нет.
6. **Шапка `GaloisQ23.v`** (стр. 12–14): «the bijection { subgroups of V4 } <-> { intermediate fields } is
   exhibited explicitly and shown inclusion-reversing» — в файле соответствие дано комментарием, а обращение
   включений — одной импликацией между двумя условиями на координаты.
7. **`FieldExtension.v:164–167`.** `tower_law_concrete : (3 * 2 = 6)%nat` с комментарием о
   $[ℚ(\sqrt2,\sqrt[3]3):ℚ]$ — арифметическое равенство.


## 04.12.2026 — сверка правок Carbon

Цитаты обновлены: 4; записей снято (фраза убрана или заменена правкой): 1.
- СНЯТА 237 [Group]: Аналогично `GroupTheory.v`: `Record Group` (см. также движок разрешимости главы 11.5, где абстрактная группа используется по-настоящему).
