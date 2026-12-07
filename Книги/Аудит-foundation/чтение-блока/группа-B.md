# Группа B — «Исключённое третье, Непротиворечие, Достаточное основание»

Чтение девяти файлов `src/foundation` целиком (шапка, определения, утверждения, доказательства). Сверено с
таблицей допущений `pa-all.tsv` (все утверждения группы — «Closed under the global context», кроме трёх в
`BinarityVsTotality.v`, стоящих на `Classical_Prop.classic`), с механической пробой (отметки есть только у
`Binarity.v` и `BinarityVsTotality.v`) и с подписями `block-files.json`. Ничего не собиралось и не менялось.

---

## Binarity.v

Что файл доказывает на деле. Для типа `Inductive Side := Marked | Unmarked` — что конструкторы различны
(`L2_exclusive : Marked <> Unmarked`) и что других нет (`L3_exhaustive`). Отдельно — арифметика функции
`two_pow` (степень двойки на `nat`): значения при 0…6 и 10, монотонность, положительность, уравнение
`two_pow (S K) = 2 * two_pow K`. Всё без аксиом; файл не импортирует ничего из проекта (только Stdlib).

Подпись на сайте: «у стороны различения ровно два значения; каждое новое различение удваивает число состояний» —
первая половина соответствует (для типа, объявленного с двумя конструкторами); вторая расходится по существу
опоры: «число состояний» в файле не считается, а определено как `two_pow n`, и «удвоение» — определяющее
уравнение этой функции (находка 1).

Находки:
1. [ФОРМУЛА / ПОДПИСЬ] строка 58, `new_dist_doubles`: обещано — «каждое новое различение удваивает число
   состояний» (подпись), «Number of bits = number of distinctions» (строка 71); формула —
   `forall K, microstates (S K) = (2 * microstates K)%nat`, где `Definition microstates (n : nat) : nat := two_pow n`
   и `two_pow (S K') => (2 * two_pow K')%nat` по определению. Равенство раскрывается определением
   (`simpl. reflexivity.`). Состояния нигде не перечисляются и не считаются: нет типа конфигураций из K сторон,
   нет связи между `Side` и `two_pow` ни в одном утверждении.
   вес: умеренно; уверенность: высокая.
2. [ШАПКА] строки 3–4 и 62: обещано — «R: Binary = derived from distinction», «Binary code DERIVED from L2+L3»;
   формулы — `L2_exclusive : Marked <> Unmarked` (доказано `discriminate`) и
   `L3_exhaustive : forall s : Side, s = Marked \/ s = Unmarked` (доказано `destruct`). Это свойства объявления
   типа с двумя конструкторами: двоичность вложена определением `Side`, а не выведена. Из этих двух лемм в файле
   дальше ничего не выводится (вся часть про `two_pow` их не использует); понятие различения из проекта
   (`Distinction`) не импортировано.
   вес: умеренно; уверенность: высокая.
3. [ШАПКА] строки 61 и 72: обещано — «Landauer: erasing = violating L5. Cost = k T ln(2) per bit», «This is the
   BRIDGE: distinction count = entropy (up to k ln2)»; утверждений о стирании, энтропии, законе L5 в файле нет —
   это только комментарии.
   вес: мелко; уверенность: высокая.
4. [ДУБЛЬ] строки 19, 55, 68: `exactly_two_sides` — та же формула, что `L3_exhaustive` (доказательство
   `exact L3_exhaustive`), причём имя обещает «ровно два», а формула даёт только «не больше этих двух»
   (различность — в `L2_exclusive`); `more_dist_more_states` — это `pow_monotone` после раскрытия `microstates`;
   `pow_double` и `new_dist_doubles` — одно и то же уравнение.
   вес: мелко; уверенность: высокая.
5. [ИМЯ] строка 74, `pow_strict_monotone`: имя — «строгая монотонность»; формула —
   `forall K, (two_pow K < two_pow (S (S K)))%nat`, то есть сравнение K с K+2; для соседних значений строгое
   неравенство не записано (оно верно, но не утверждается).
   вес: мелко; уверенность: высокая.

Отметки пробы: `L3_exhaustive` (DUP) — безобидно: исходная лемма, дубль — её повторение ниже;
`exactly_two_sides` (DUP, ALIAS) — существенно (вес мелкий): тот же факт под именем, обещающим больше, — находка 4;
`pow_monotone` (EQV) — безобидно: исходная арифметическая лемма; `more_dist_more_states` (EQV) — существенно
(вес мелкий): монотонность `2^K` под именем о «различениях и состояниях», которых в формуле нет, — находки 1, 4.

---

## BinarityVsTotality.v

Что файл доказывает на деле. Без аксиом: `L3_binarity : forall P : Prop, ~ ~ (P \/ ~ P)` (двойное отрицание
исключённого третьего — интуиционистская теорема), `pending_binarity : forall D : PendingDistinction,
~ ~ (p_pos D \/ p_neg D)`, `L2_constructive : forall P : Prop, ~ (P /\ ~ P)`. На `classic`:
`classic_decides : forall P : Prop, decided P` (где `decided P := P \/ ~ P`), `totality_completes` (всякий
незавершённый акт достраивается до `Distinction` с теми же сторонами) и равенство по определению
`distinction_of P = actualize (pending_of P) (classic P)`. Леммы `actualize_sides`, `L3_completed`,
`distinction_of_is_actualization` верны раскрытием определений — файл сам это оговаривает («trivially, by
projection», «by pure conversion»), слова и формулы здесь согласны.

Подпись на сайте: «закон расщеплён: бинарность — теорема без аксиом, в том числе для незавершённого акта;
тотальность — ровно допущение `classic`» — соответствует (`L3_binarity`, `pending_binarity` замкнуты;
`decided P` по определению и есть формула `classic`).

Находки:
1. [ФОРМУЛА] строка 61, `side_binarity`: обещано — «the value-space of every distinction has exactly two cells»
   (шапка, строки 5–6), «Binarity of the value-space: once a status is assigned, it is one of exactly two. No
   third value exists to assign»; формула — `forall s : Side, s = Pos \/ s = Neg` для типа
   `Inductive Side : Type := Pos | Neg`, объявленного двумя строками выше. Тип `Side` больше нигде в файле не
   используется: ни в `PendingDistinction`, ни в `Distinction`, ни в `actualize`. Утверждение говорит о
   собственном объявлении, а не о «пространстве значений всякого различения»; в итоговой сводке оно стоит первым
   среди трёх «теорем о бинарности».
   вес: умеренно; уверенность: высокая.
2. [ШАПКА] строки 28–31, 155–160, 204–206: обещано — «its eternalist reading is refuted in TotalityNow.v»,
   «its eternalist ontological reading («every potential is already secretly answered») is REFUTED in the sister
   file»; речь о чтении аксиомы `classic`. Файл `TotalityNow.v` сюда не импортирован, а опровергнутая там формула
   `eternalism` не содержит ни `classic`, ни `decided`, ни какой-либо дизъюнкции `P \/ ~ P`: она говорит
   «разрешённое на шаге 0 осуществится на каком-то шаге». Формальной связи между опровергнутой формулой и
   тотальностью нет (подробнее — `TotalityNow.v`, находка 1).
   вес: умеренно; уверенность: средняя.
3. [ОПОРА] строки 6–8 и 104: обещано — бинарность есть «the law derivable from the act of distinction itself
   (co-definition of the sides + exclusivity, i.e. L1 + L2)»; на деле `L3_binarity` не читает никаких посылок
   (чистая логика для любого `P`), `pending_binarity` читает только половину поля `p_codef`
   (`proj2 (p_codef D)`: из `~ p_pos` следует `p_neg`). Поле `p_exclusive` («L2, built in») ни одна теорема о
   бинарности не читает; оно нужно лишь для заполнения поля в `actualize` и само следует из `p_codef`.
   вес: мелко; уверенность: высокая.
4. [ДУБЛЬ] строка 104, `pending_binarity`: подано как отдельный результат («Binarity holds already for a PENDING
   act»); при поле `p_codef : p_neg <-> ~ p_pos` формула `~ ~ (p_pos D \/ p_neg D)` — это `L3_binarity (p_pos D)`
   с заменой `~ p_pos` на равносильное. Запись `PendingDistinction` есть высказывание вместе с равносильным его
   отрицанию; «незавершённость» в формуле ничем не выражена (такой записью снабжается любое `P`, см. `pending_of`).
   вес: мелко; уверенность: высокая.
5. [ШАПКА] строки 10–13 и 32–35: обещано — тотальность «NOT provable», «NOT forced (Kripke models of CIC where
   it fails witness independence)»; утверждения о недоказуемости в файле нет (и внутри системы быть не может) —
   это ссылка на внешнюю метатеорему, а не результат файла. Там же, строка 127: «D(K) grows by applications of
   `actualize`» — объекта `D(K)` в файле нет.
   вес: мелко; уверенность: высокая.

Отметки пробы: `L3_binarity` (TAUT) — безобидно: интуиционистская тавтология и есть заявленное содержание
(«доказуемо без аксиом»); `L2_constructive` (TAUT) — безобидно: то же, подано как сравнение; `classic_decides`
(ALIAS) — безобидно: открыто подано как переформулировка `classic`.

---

## DynamicBoundaryLPO.v

Что файл доказывает на деле. `boundary_frontier_is_lpo : MCT_nat <-> LPO`, где
`MCT_nat := forall f, nf_nondecreasing f -> nf_bounded f -> nf_eventually_const f` и
`LPO := forall g : nat -> bool, (exists n, g n = true) \/ (forall n, g n = false)`. Оба направления доказаны
содержательно: `mct_implies_lpo` — через индикаторный поток `f_lpo`, `lpo_implies_mct` — индукцией по границе.
Без аксиом; оба принципа — определения-высказывания, ни один не утверждается. Определения потоков совпадают
дословно с `DynamicBoundaryFrontier.v` (строки 67–70 там), как и сказано в шапке.

Подпись на сайте: «монотонный ограниченный процесс на натуральных стабилизируется ровно тогда, когда верен LPO;
доказано без аксиом» — соответствует в чтении «всякий такой процесс»: доказана равносильность двух принципов
(принцип о всех процессах и LPO), а не утверждение об отдельном процессе.

Находок нет. Шапка сама ограничивает притязание: равносильность известна в обратной математике, новым названо
машинное доказательство без аксиом; «лицо остановки» (halting) названо цитатой, и в файле его действительно нет;
слова «край динамической границы» в формулу не входят — формула есть ровно `MCT_nat <-> LPO`.

Отметки пробы: отметок нет.

---

## H1ConstructivityDecidable.v

Что файл доказывает на деле. `decide_elementZ : forall D : Z, {ElementZ D} + {~ ElementZ D}`, где
`ElementZ D := exists r : Q, (r * r == inject_Z D)%Q`: вопрос «является ли целое D квадратом рационального»
разрешим — без аксиом; отсюда `element_or_rolelimit : forall D : Z, ElementZ D \/ role_limit D`. Опора настоящая:
`decide_sqrt` (SortDecidable.v) и `rational_square_is_perfect` (GeneralSqrt.v) в доказательстве работают.
Примеры: `ElementZ 36`, `role_limit 5`, `role_limit 32`, `role_limit (-3)`.

Подпись на сайте: «для конкретного целого вопрос «есть ли рациональный квадратный корень» решён без аксиом: этот
случай закона — теорема» — соответствует (формула — для всякого целого D).

Находки:
1. [ИМЯ] строка 149, `H1_constructive_half_is_theorem`: обещано — «turning the H1 flagship from OBSERVATION into
   a THEOREM on a class», «THAT is exactly the "Element side is the constructive side" clause of H1», «The
   finitization boundary IS the constructivity boundary HERE, as a theorem» (строка 145); формула —
   `(forall D : Z, ElementZ D \/ role_limit D) /\ (forall D : Z, ~ (ElementZ D /\ role_limit D)) /\ ElementZ 36
   /\ role_limit 5 /\ role_limit 32 /\ role_limit (-3)`. Формула говорит: сортировка «квадрат / не квадрат»
   разрешима. О «границе конструктивности» в ней ничего нет: на этом классе и стороны «role-limit» доказаны без
   аксиом (`rolelimit_5`, `rolelimit_32`, `rolelimit_neg3`), то есть обе стороны границы финитизации здесь
   конструктивны, а место, где «LEM становится аксиомой», живёт только в комментариях. Шапка сама оговаривает
   пределы («НЕ общий сорт», «НЕ „role-limit требует РОВНО classic“»), но имя теоремы и фраза строки 145 их
   не несут.
   вес: умеренно; уверенность: средняя.
2. [ФОРМУЛА] строка 101, `not_both`: обещано — «The dichotomy is EXCLUSIVE: nothing is both Element and
   role-limit (nothing between)»; формула — `forall D : Z, ~ (ElementZ D /\ role_limit D)` при
   `role_limit D := ~ ElementZ D`, то есть `~ (A /\ ~ A)` — верно для любого предиката. Входит вторым конъюнктом
   в итоговую теорему.
   вес: мелко; уверенность: высокая.
3. [ШАПКА] строки 108–129: комментарии к примерам говорят о матрицах («the integer 3-4-5 boost [[5,3],[3,5]]
   has Δ = tr²−4det = 100−64 = 36», матрица Фибоначчи, матрица Пелля, эллиптическая порядка 6); в формулах матриц,
   следа, определителя нет — леммы о числах 36, 5, 32, −3. `ElementZ` определён для любого целого; слово
   «дискриминант» в формулы не входит.
   вес: мелко; уверенность: высокая.

Отметки пробы: отметок нет.

---

## RoleLimitLadder.v

Что файл доказывает на деле. `role_limit_ladder : (LPO_omega -> LPO) /\ (LPO -> WLPO) /\ (WLPO -> LLPO) /\
(LPO -> MP) /\ (LEM -> LPO) /\ (LEM -> LPO_omega)` — цепочка импликаций между принципами всеведения и их
следование из исключённого третьего; все шесть доказаны содержательно, без аксиом (`LEM` — посылка, не аксиома).

Подпись на сайте: «лестница принципов всеведения для неограниченного поиска (LPO, WLPO, LLPO); исключённое третье
влечёт их все» — соответствует (`lem_lpo` и цепочка `lpo_wlpo`, `wlpo_llpo`).

Находки:
1. [ШАПКА] строки 1–4, 28–29, 54, 145, 163: обещано — «the role-limit side … is NOT FLAT -- it is a LADDER»,
   «the cascade boundary demands strictly more omniscience than a single one», «The cascade rung is genuinely
   ABOVE LPO», «лестница всеведения LLPO<WLPO<LPO<LPO_omega»; формулы — только импликации (`LPO_omega -> LPO`
   и т. д.). Из доказанного не следует, что ступени различны: ничто в файле не исключает, что все четыре
   принципа равносильны. Строгость не доказана — и шапка сама говорит это в строках 35–38 («NOT proved …
   CITED and STOPPED»); но заголовок, комментарий перед `lpo_omega_lpo` и знаки «<» говорят больше формул.
   вес: умеренно; уверенность: высокая.
2. [ШАПКА] строки 24–27 и 41–42: обещано — «THE BOUNDARY-OBJECT -> RUNG MAP (the genuine placement)»,
   «GENUINE-mine … (b) the boundary-object -> rung MAP»; в файле нет ни одного утверждения, помещающего объект на
   ступень: `DynamicBoundaryLPO.v`, `Delta1`, `DecidableBoundary` не импортированы, `LPO` определён заново,
   а «каскад → LPO_omega» — это само определение `LPO_omega`. Карта существует только в комментариях; названный
   вклад файла формулой не представлен.
   вес: умеренно; уверенность: высокая.
3. [ШАПКА] строка 35: список недоказанных необратимостей записан как «LPO_omega ↛ LPO, LPO ↛ WLPO, WLPO ↛ LLPO» —
   в том же направлении, в котором ниже доказаны леммы `lpo_omega_lpo`, `lpo_wlpo`, `wlpo_llpo`. Недоказанными
   остаются обратные стрелки (LPO ↛ LPO_omega и т. д.); в шапке — описка, противоречащая формулам.
   вес: мелко; уверенность: высокая.

Отметки пробы: отметок нет.

---

## TotalityNow.v

Что файл доказывает на деле. Всё — о собственной малой модели: `State` — пара булевых (`apples`, `juice`),
`Step` — отношение с тремя конструкторами. Доказано без аксиом: `eternalism_refuted : ~ eternalism` (есть
законный ход `rot_run`, на котором разрешённое не осуществляется), `potential_expires`, `freedom_two_continuations`
(из `s0` два разных шага), `totality_now` (булево значение равно `true` или `false`). Файл сам оговаривает
(строки 198–204), что модель — «носитель утверждения» и метафизику не доказывает.

Подпись на сайте: «тотальность — режим счёта о «сейчас»: наличное определено, будущее ветвится, нереализованный
потенциал истекает» — соответствует: у каждой из трёх частей есть теорема модели (`totality_now`,
`future_not_readable`, `potential_expires`); с оговоркой находок 2–3 — в модели это верно по построению.

Находки:
1. [ИМЯ] строки 155 и 161, `eternalism`, `eternalism_refuted`: обещано — «the eternalist reading of totality
   («всякий потенциал уже втайне отвечен — «будет, но скрыто»») is REFUTED by a counterexample-theorem»;
   формула — `forall run : nat -> State, (forall n, Step (run n) (run (S n))) -> permitted (run 0) = true ->
   exists n, realized (run n) = true`. Формула говорит «разрешённое в начале осуществится на всяком законном
   ходе» (из «может быть» следует «будет»). Тотальности она не касается: в ней нет ни `P \/ ~ P`, ни `decided`,
   ни `classic` из парного файла. Чтение «всякий вопрос о будущем уже имеет ответ — да или нет» этой теоремой
   не опровергнуто: для каждого хода модели ответ определён, и `totality_now` верна на каждом его шаге.
   Опровергнуто более сильное: «ответ всегда — да». Слова «потенциал втайне отвечен» шире формулы.
   вес: умеренно; уверенность: средняя.
2. [ФОРМУЛА] строка 176, `totality_now` (и первый конъюнкт `totality_is_about_now`, строка 187): обещано —
   «Totality is a predicate of the ACTUAL sub-field of the current step … and is NEVER applicable to the future»;
   формула — `(realized s = true \/ realized s = false) /\ (permitted s = true \/ permitted s = false)` —
   дихотомия типа `bool`, верная для любой булевой функции и для состояния на любом шаге, включая будущие
   `run n`. «О сейчас, а не о будущем» формулой о тотальности не выражено; будущее представлено отдельным
   фактом о ветвлении `Step`. Файл это признаёт («by construction of the actual layer»).
   вес: мелко; уверенность: высокая.
3. [ФОРМУЛА] строки 68, 72, 92, 100: `permitted_without_realized`, `realized_without_permission_left`
   («The two axes are independent») — значения двух полей двух конкретных записей, `reflexivity`: независимость
   вложена тем, что `State` — пара двух булевых. `freedom_two_continuations` / `future_not_readable`
   («Freedom», «the successor is not a function of the present») — формула
   `exists s s1 s2, Step s s1 /\ Step s s2 /\ s1 <> s2`: существует одно ветвящееся состояние; ветвление вложено
   определением `Step` (у `step_make` и `step_rot` одна и та же посылка `apples s = true`). Из четырёх состояний
   ветвится одно (`s0`): для `(true, true)` оба конструктора дают одно и то же, при `apples = false` шаг
   единственный. `future_not_readable` — та же теорема в кванторной упаковке, повторённая вторым конъюнктом
   итога.
   вес: мелко; уверенность: высокая.

Отметки пробы: отметок нет.

---

## RoleToSUNGrounding.v

Что файл доказывает на деле. Элементарные факты о парах рациональных чисел (`RoleState := (Q * Q)`):
предикаты `actual_positive` и `actual_negative` несовместны (`L2_holds_on_actualized`); при обеих ненулевых
амплитудах ни один из них не выполнен (`superposition_is_potential_not_both`); перестановка, знак −1 и поворот с
`c*c + sn*sn == 1` сохраняют `x*x + y*y`; `1 + (−1) = 0`; сумма двух неотрицательных равна нулю только при
нулевых слагаемых. Плюс три «теоремы», читающие таблицу `status`, составленную вручную. Без аксиом; из проекта
ничего не импортировано.

Подпись на сайте: «в модели суперпозиция — потенциал без актуализованного полюса; на актуализованном уровне
Непротиворечие выполняется» — соответствует формулам (`superposition_is_potential_not_both`,
`L2_holds_on_actualized`); оба факта верны по построению определений (находка 4), слово «в модели» это отчасти
оговаривает.

Находки:
1. [ФОРМУЛА] строки 197–231 и 252: `status`, `linearity_is_potentiality_not_posit`, `no_antilaw_posit`, третий
   конъюнкт `born_exponent_is_derived`, последний конъюнкт `role_to_SUN_attempt`: обещано — «LEDGER: Unitarity —
   DERIVED … SpecialDet — DERIVED … BornWeight — DERIVED», «★ No requirement is an anti-law POSIT»; формулы —
   `status Linearity = RoleLimit` (`reflexivity`), `forall r, status r <> Posit` (`destruct r; simpl;
   discriminate`), `status BornWeight = Derived`. Это чтение ярлыков, которые автор сам вписал в
   `Definition status`: теоремы были бы верны при любых ярлыках в таблице. Ни один ярлык «Derived» не связан
   формулой с теоремами файла; «нет постулата» значит лишь, что слово `Posit` в таблицу не вписано.
   вес: существенно; уверенность: высокая.
2. [ИМЯ] строка 223, `born_exponent_is_derived`: обещано — «the exponent 2 is DERIVED», «p=2 is the unique
   rotation invariant», «among the p-norms ONLY p=2 survives the rotation» (строки 156–159, 217–222); формула —
   `(forall c sn x y, c*c + sn*sn == 1 -> dist_form (apply2 (rot c sn) (x, y)) == dist_form (x, y)) /\
   1 < Qabs (3#5) + Qabs (4#5) /\ status BornWeight = Derived`. Единственность показателя не утверждается:
   из всех p затронут один (p = 1), и тот — числовым неравенством `1 < 7/5`, в котором нет ни `rot`, ни
   `apply2`. Показатель 2 заранее вписан и в посылку (`c*c + sn*sn == 1` — «поворот» задан через 2-норму), и в
   определение `dist_form`. Вероятностей и борновского веса в файле нет. Названная опорой
   `BornRuleDescent.only_square_conserved` не импортирована и имеет ту же форму (тождество для 2-нормы и то же
   неравенство). Третий конъюнкт — ярлык из таблицы (находка 1).
   вес: существенно; уверенность: высокая.
3. [ШАПКА] строки 1, 29–30, 163: обещано — «deriving role→SU(N)», «Unitarity — DERIVED», «SpecialDet — DERIVED
   (factor the reflexive global phase — phase_preserves_dist)», «★ det=1 DERIVED»; в файле нет ни SU(N), ни
   параметра N, ни группы, ни комплексных чисел, ни определителя. `phase_preserves_dist` говорит, что умножение
   на −1 сохраняет `x*x + y*y`; `swap` (определитель −1) сохраняет ту же форму (`swap_preserves_dist`), так что
   условие det = 1 в формулах ничем не выделено. «Унитарность выведена» — это тождество
   `(c*c + sn*sn) * (x*x + y*y)`; обратного (всякое сохраняющее преобразование таково) нет. Итоговая теорема
   названа честнее — `role_to_SUN_attempt`.
   вес: умеренно; уверенность: высокая.
4. [ФОРМУЛА] строки 82, 90, 111: `L2_holds_on_actualized`, `superposition_is_potential_not_both`,
   `resolution_actualizes`: обещано — «★ L2 (non-contradiction) HOLDS on the actualized level», «L2
   (Law_of_NonContradiction, ~(positive ∧ negative)) … is PRESERVED»; определения —
   `actual_positive s := has_pos_amp s /\ amp_minus s == 0`,
   `actual_negative s := amp_plus s == 0 /\ has_neg_amp s`: каждое требует нулевой другой амплитуды, поэтому
   несовместность вписана в сами определения (доказательство сталкивает `amp_minus s == 0` с её отрицанием).
   Так же `in_potential := has_pos_amp s /\ has_neg_amp s` по определению исключает оба «актуальных» предиката,
   а `resolve_plus s := (amp_plus s, 0)` по определению даёт «актуализованный» полюс. Закон проекта
   (`Law_of_NonContradiction`, `Distinction`) не импортирован и в формулах не участвует.
   вес: умеренно; уверенность: высокая.
5. [ШАПКА] строки 211–213 и 237–244 против строк 24–40: комментарий перед `no_antilaw_posit` — «plus ONE honest
   Open residual (the Born weight)», итоговый комментарий — «Born weight Open», «with one Open residual (Born)»;
   шапка и таблица — «NO open residual», «the Born weight is closed», `BornWeight => Derived`. Слова файла
   противоречат друг другу; значения «Open» в типе `ToSStatus` (`Derived | RoleLimit | Posit`) нет вовсе.
   вес: умеренно; уверенность: высокая.
6. [ИМЯ] строки 160 и 176: `one_norm_broken_by_rotation` — формула `1 < Qabs (3#5) + Qabs (4#5)`, поворота в
   ней нет; `interference_cancels` — формула `exists a b : Q, ~ (a == 0) /\ ~ (b == 0) /\ a + b == 0`
   (свидетель 1 и −1): существуют два ненулевых рациональных с нулевой суммой; амплитуд и состояний
   (`RoleState`) в формуле нет.
   вес: мелко; уверенность: высокая.

Отметки пробы: отметок нет (проба не отметила чтение таблицы `status`; см. находку 1).

---

## EquipartitionFromL4.v

Что файл доказывает на деле. В секции с произвольными `Config`, `distinguishes`, `weight` и посылкой
`L4_sufficient_reason : forall a b, ~ (weight a == weight b) -> distinguishes a b` — её контрапозицию
`indifference_from_L4 : forall a b, ~ distinguishes a b -> weight a == weight b` (через разрешимость `Qeq`).
Отдельно — арифметика: из `k * w == 1` следует `w == 1 / k` (`equipartition_value`, частный случай при 2 —
`equipartition_value_2`). Без аксиом; импортирован только Stdlib.

Подпись на сайте: «альтернативы, которые нечем различить, получают равный вес: принцип безразличия как следствие
закона» — первая часть совпадает с заключением теоремы; «как следствие закона» расходится: «закон» в файле —
посылка теоремы, записанная прямо о весах и равная заключению по контрапозиции (находка 1).

Находки:
1. [ОПОРА / ИМЯ] строки 62 и 67, `L4_sufficient_reason`, `indifference_from_L4`: обещано — «The "softest
   principle" REDUCES to a CORE ToS law», «So equipartition is not a soft separate bottom -- it is L4»; формула
   после закрытия секции — `forall Config distinguishes weight, (forall a b, ~ (weight a == weight b) ->
   distinguishes a b) -> forall a b, ~ distinguishes a b -> weight a == weight b`. «L4» здесь — местная
   `Hypothesis`, написанная сразу в терминах весов; заключение — её контрапозиция (посылка и заключение
   классически равносильны). `distinguishes` и `weight` — произвольные переменные; никакая формализация закона
   L4 из проекта не участвует. Принцип безразличия не выведен из закона, а вложен в посылку под именем закона.
   Шапка честно говорит «CONTRAPOSITIVE», но слова «REDUCES to a CORE ToS law» и подпись на сайте обещают больше.
   вес: существенно; уверенность: высокая.
2. [ШАПКА] строки 12–14 и 29: обещано — «Together: equipartition = L4 (qualitative indifference) + normalization
   (the 1/N value)», «L4 + (Qeq decidable) => undistinguished => equal weight ; + normalization => each = 1/N»;
   совместного утверждения в файле нет. `equipartition_value` — формула
   `inject_Z (Zpos k) * w == 1 -> w == 1 / inject_Z (Zpos k)`: деление равенства `k * w = 1` на k; в ней нет ни
   `Config`, ни `weight`, ни `distinguishes`, ни суммы по альтернативам («k равных весов в сумме 1» заменено
   произведением). Две части файла формулой не соединены. `equipartition_value_2` — её частный случай.
   вес: умеренно; уверенность: высокая.

Отметки пробы: отметок нет.

---

## MetaPairStrength.v

Что файл доказывает на деле. Для любого отношения: строгий порядок (иррефлексивность и транзитивность) даёт
асимметрию и отсутствие циклов (`order_asym`, `order_no_mediated_cycle`); есть строгий порядок с бесконечным
спуском — `(Z, <)` (`order_does_not_give_anti_regress`); фундированность исключает бесконечный спуск
(`wf_no_infinite_descent`); `level_lt` фундировано (`level_lt_wf`, через `level_lt_depth` из ядра), отсюда
требования мета-пары для иерархии уровней. Всё без аксиом; шапка честно называет факты стандартной теорией
порядка.

Подпись на сайте (страница «Достаточное основание»): «строгий порядок сам допускает бесконечный спуск; конечность
спуска даёт фундированность основания» — соответствует в чтении «фундированность даёт конечность спуска»
(`well_founded R -> ~ has_infinite_descent R`); обратное чтение («из конечности спуска следует фундированность»)
в файле не доказано.
Подпись на сайте (страница «Порядок»): «строгий порядок даёт асимметрию и отсутствие циклов; конечность спуска
добавляет фундированность» — соответствует (с той же оговоркой о направлении).

Находки:
1. [ШАПКА] строки 1, 9–10, 154–156: обещано — «Disentangling the two meta-roles: L5/order yields N, L4/grounding
   yields anti-regress», «strict_order isolates the L5/Порядок role; well_founded isolates the L4/ЗДО role»,
   «neither reduces to the other»; формулы — (а) строгий порядок даёт N, (б) существует строгий порядок с
   бесконечным спуском, (в) фундированность исключает спуск. Доказана одна сторона разделения: порядок не даёт
   анти-регресса. Вторая сторона («фундированность не даёт строгого порядка») не доказана. Более того, по
   импортированной `meta_pair_demands` (GroundedOrderedStructure.v, строка 151) одна фундированность уже даёт
   иррефлексивность, асимметрию и отсутствие циклов — то есть N «едет» и на половине L4; сам файл этим
   пользуется (`tos_hierarchy_models_meta_pair` выводит все пять требований из одной `level_lt_wf`). Доказано
   «фундированность строго богаче по следствиям» (как и сказано в строках 15–16 шапки), а не «ни одна не
   сводится к другой».
   вес: умеренно; уверенность: высокая.
2. [ШАПКА] строки 17 и 106: обещано — «well_founded = finite descent = termination», «Well-foundedness = no
   infinite descent»; формула — только `well_founded R -> ~ has_infinite_descent R`. Обратная импликация не
   доказана (в общем виде она требует классической логики и зависимого выбора); знак «=» шире формулы.
   вес: мелко; уверенность: высокая.
3. [ФОРМУЛА] строка 157, четвёртый конъюнкт `meta_pair_strength_capstone`: комментарий — «the ToS hierarchy
   realizes both — a well-founded grounding order»; конъюнкт — одно `well_founded level_lt`. Что `level_lt` —
   строгий порядок в смысле `strict_order`, в файле не утверждается (транзитивность `level_lt_trans` есть в
   ядре, но не привлечена); «оба» держится на одной фундированности.
   вес: мелко; уверенность: высокая.
4. [ИМЯ] строка 119, `finitization_boundary_on_order`: обещано — «The finitization boundary H1, read on the SAME
   order <»; формула — `(~ has_infinite_descent lt) /\ has_infinite_descent Z.lt`: два стандартных факта о двух
   разных отношениях (на `nat` и на `Z`; «тот же порядок» — только по знаку), «границы H1» в формуле нет. Там
   же, строки 14 и 76: «a strict (even total) order», «a strict TOTAL order» — тотальность в `strict_order` не
   входит и нигде не утверждается.
   вес: мелко; уверенность: высокая.
5. [ДУБЛЬ] строки 108, 133, 137, 142: `wf_no_infinite_descent` — переформулировка импортированной
   `no_infinite_descent`; `P1_from_meta_pair` и `no_infinite_level_regress` — первый и пятый конъюнкты
   `tos_hierarchy_models_meta_pair`; `P1_from_meta_pair` — то же высказывание, что `P1_no_self_membership` ядра
   (файл это говорит сам). Доказательство `P1_from_meta_pair` опирается только на фундированность (половину L4),
   а не на «пару».
   вес: мелко; уверенность: высокая.

Отметки пробы: отметок нет.

---

## Итог группы

Девять файлов; 32 находки: существенно — 3, умеренно — 13, мелко — 16. Без находок — `DynamicBoundaryLPO.v`
(равносильность `MCT_nat <-> LPO` доказана честно и без аксиом). Содержательно честны также ядро
`H1ConstructivityDecidable.v` (`decide_elementZ`), цепочка импликаций `RoleLimitLadder.v`, расщепление
`L3_binarity` / `classic_decides` в `BinarityVsTotality.v`.

Самые весомые находки:
1. `EquipartitionFromL4.v`, `indifference_from_L4` (существенно): «закон L4» — местная посылка, написанная о
   весах; теорема — её контрапозиция; принцип безразличия вложен в посылку, а не выведен из закона проекта;
   подпись на сайте говорит «как следствие закона».
2. `RoleToSUNGrounding.v`, таблица `status` (существенно): «Derived», «нет постулата», «борновский вес выведен» —
   чтение ярлыков, вписанных автором в определение (`reflexivity`); с теоремами файла ярлыки формулой не связаны.
3. `RoleToSUNGrounding.v`, `born_exponent_is_derived` (существенно): единственность показателя 2 не утверждается
   (один числовой пример против p = 1, без поворота в формуле); показатель 2 заранее вписан в посылку и в
   `dist_form`; SU(N), определителя, вероятностей в файле нет.
4. `TotalityNow.v`, `eternalism_refuted` (умеренно) и ссылка на неё в `BinarityVsTotality.v`: опровергнута
   формула «разрешённое осуществится», не содержащая ни `classic`, ни дизъюнкции; чтение тотальности «всякий
   вопрос о будущем уже отвечен — да или нет» этой теоремой не затронуто.
5. `Binarity.v`, `new_dist_doubles` и шапка «Binary DERIVED from L2+L3» (умеренно): «удвоение числа состояний» —
   определяющее уравнение `two_pow`; состояния не считаются, тип `Side` с функцией `two_pow` не связан; двоичность
   вложена объявлением типа.
6. `MetaPairStrength.v`, «neither reduces to the other» (умеренно): доказана одна сторона разделения; по
   импортированной лемме фундированность сама даёт все требования N, так что карта «N — от L5, анти-регресс —
   от L4» односторонняя.
7. `RoleLimitLadder.v`, «NOT FLAT», «strictly more», «<» (умеренно): доказаны только импликации; строгость
   ступеней и «карта объект → ступень» в формулах отсутствуют (первое шапка признаёт сама).
