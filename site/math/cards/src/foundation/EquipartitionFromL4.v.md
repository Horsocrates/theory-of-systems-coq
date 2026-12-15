---
file: "src/foundation/EquipartitionFromL4.v"
status: audited
title: "Равные веса неразличённых альтернатив: контрапозиция посылки о весах и
  значение 1/N из нормировки"
title_en: "Equal weights of undistinguished alternatives: the contrapositive of
  a premise about weights and the value 1/N from normalization"
summary: "Посылка: разница весов двух конфигураций требует различающего
  основания; текст файла читает её как закон L4 для весов. Из посылки выведено
  безразличие — неразличённые конфигурации имеют равные веса; с нормировкой на
  конечном списке каждый вес равен 1/N. Все утверждения — без аксиом."
summary_en: "The premise: a difference in the weights of two configurations
  requires a distinguishing ground; the text reads it as the law L4 for weights.
  From it indifference is derived: undistinguished configurations have equal
  weights; with normalization over a finite list each weight is 1/N. No axioms."
tags: []
key:
  [
    indifference_from_L4,
    reason_premise_iff_indifference,
    indifference_gives_reason_up_to_double_negation,
    reason_premise_can_fail,
    equipartition_value,
    equipartition_of_undistinguished
  ]
uniqueness: { score: 2, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "e6ac279e5355087ee354f11d161778bc477d7aa1"
---

<!-- Строка заголовка в коде: indifference as the contrapositive of a premise about weights (L4: the text).
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос, на чём держится равенство весов у альтернатив, между которыми нет различения, и откуда берётся значение $1/N$. Даны три произвольные вещи: тип конфигураций `Config`, отношение «различены» между двумя конфигурациями `distinguishes` (ниже $D(a,b)$) и вес `weight` — рациональное число $w(a)$, приписанное каждой конфигурации. Посылка записана прямо о весах: если веса $a$ и $b$ не равны, то $a$ и $b$ различены, — разница весов требует различающего основания. Текст файла читает эту посылку как закон достаточного основания L4, записанный для весов, и даёт ей имя `L4_sufficient_reason`; закон L4 проекта (`LawsFromDistinction.v`) в формулы файла не входит — это чтение текста. Тем же чтением файл продолжает соседний `EnergyAsActualizationRate.v`: равнораспределение, названное там остатком, здесь приведено к посылке о весах и нормировке.

Ход — две половины и теорема, которая их соединяет. Первая половина: при посылке неразличённые конфигурации имеют равные веса (безразличие). Это контрапозиция посылки; двойное отрицание в ней снимается разрешимостью равенства рациональных чисел. Посылка и безразличие — одно утверждение в двух видах: при разрешимом отношении «различены» они равносильны, а в общем случае из безразличия посылка следует с точностью до двойного отрицания. Посылка остаётся условием на веса: предъявлены веса, для которых она неверна. Вторая половина — нормировка: из $k \cdot w = 1$ следует $w = 1/k$. Соединяет половины теорема о конечном списке: при посылке, если никакие две конфигурации списка не различены и веса списка в сумме дают 1, каждый вес равен $1/N$, где $N$ — длина списка. Все утверждения файла — без аксиом. Равновероятность различимых микросостояний, равновесие и чтение «энергия — темп преемственности» формул в файле не имеют: это его горизонт.

## Главное

- При посылке «если $w(a) \neq w(b)$, то $D(a,b)$» неразличённые конфигурации имеют равные веса: из $\neg D(a,b)$ следует $w(a) = w(b)$. Это контрапозиция посылки, без аксиом: равенство рациональных чисел разрешимо. Тип конфигураций, отношение и веса произвольны: `indifference_from_L4`.
- Посылка и безразличие — одно утверждение в двух видах. При посылке разрешимости отношения «различены» (для всяких $a$, $b$ верно $D(a,b) \vee \neg D(a,b)$) посылка о весах и безразличие равносильны: `reason_premise_iff_indifference`. В общем случае из безразличия следует посылка с точностью до двойного отрицания: если $w(a) \neq w(b)$, то $\neg\neg D(a,b)$, — `indifference_gives_reason_up_to_double_negation`.
- Посылка — условие на веса: в модели из двух конфигураций существуют отношение «различены» и веса, для которых она неверна (в доказательстве предъявлены отношение, которое ничего не различает, и веса 1 и 0), — `reason_premise_can_fail`.
- Нормировка одной формулой: для положительного целого $k$ и рационального $w$ из $k \cdot w = 1$ следует $w = 1/k$ — `equipartition_value`; случай $k = 2$ записан отдельно — `equipartition_value_2`. Это арифметика одного числа $w$; сумму весов по списку вводит следующий пункт.
- Сумма весов по конечному списку конфигураций — `total_weight`. Если вес каждой конфигурации списка равен $w$, сумма равна $N \cdot w$, где $N$ — длина списка: `total_of_equal_weights`.
- Две половины соединены: при посылке о весах, если никакие две конфигурации конечного списка не различены и сумма весов списка равна 1, вес каждой конфигурации списка равен $1/N$, где $N$ — длина списка (повторённая конфигурация входит в сумму и в длину столько раз, сколько стоит в списке), — `equipartition_of_undistinguished`. Без аксиом.

## Разница с ZFC

В привычном изложении принцип безразличия (Лаплас, Джейнс), известный также как принцип недостаточного основания, принимают отдельным постулатом: альтернативам, между которыми нет основания выбирать, приписывают равные вероятности; в статистической механике равновероятность микросостояний тоже берут постулатом. В теории меры над ZFC равномерная мера на конечном множестве — одно из определений, и вопрос о её основании лежит вне формализма. Здесь равенство весов — следствие явно названной посылки о весах, а обратный переход отмерен формулами: равносильность при разрешимом отношении «различены», двойное отрицание в общем случае. Классическая логика даёт контрапозицию в один шаг; здесь она получена без аксиом — через разрешимость равенства рациональных чисел. Веса — рациональные числа, список конечен, значение $1/N$ — арифметика рациональных чисел. По содержанию принцип классический.

## Уникальность

Оценка 2 из 5, вид — новая рамка: непривычная формализация известного принципа.

Новое в корпусе: принцип безразличия записан как контрапозиция явной посылки о весах, которую текст файла читает как закон достаточного основания L4 для весов; вывод проведён без аксиом. Отношение посылки и безразличия отмерено формулами — равносильность при разрешимом отношении «различены», двойное отрицание в общем случае, пример весов, для которых посылка неверна. Качественная половина (равные веса) и количественная (значение $1/N$) соединены одной теоремой о конечном списке. То, что посылка есть закон L4 проекта, — чтение текста: в формулы файла этот закон не входит.

Из классики: принцип безразличия, или недостаточного основания (Лаплас, Джейнс), и равнораспределение статистической механики; значение $1/N$ для равных весов с суммой 1 — арифметика. Доказательства короткие.

Место в своде результатов: файл входит в перечень файлов записи H78 (стрела времени: послойный реестр) — слой моста Больцмана, равнораспределение.

## About the file

The file answers the question of what the equality of weights rests on for alternatives with no distinction between them, and where the value $1/N$ comes from. Three arbitrary things are given: a type of configurations `Config`, a relation "distinguished" between two configurations `distinguishes` ($D(a,b)$ below), and a weight `weight` — a rational number $w(a)$ assigned to every configuration. The premise is written directly about weights: if the weights of $a$ and $b$ are not equal, then $a$ and $b$ are distinguished — a difference in weights requires a distinguishing ground. The text of the file reads this premise as the law of sufficient reason L4 written for weights and gives it the name `L4_sufficient_reason`; the law L4 of the project (`LawsFromDistinction.v`) does not enter the formulas of the file — this is the reading of the text. By the same reading the file continues the neighbouring `EnergyAsActualizationRate.v`: equipartition, named a residual there, is brought here to the premise about weights and normalization.

The course is two halves and a theorem that joins them. The first half: under the premise, undistinguished configurations have equal weights (indifference). This is the contrapositive of the premise; the double negation in it is removed by the decidability of the equality of rational numbers. The premise and indifference are one statement in two forms: for a decidable relation "distinguished" they are equivalent, and in the general case the premise follows from indifference up to a double negation. The premise stays a condition on the weights: weights are exhibited for which it fails. The second half is normalization: $k \cdot w = 1$ gives $w = 1/k$. The halves are joined by a theorem about a finite list: under the premise, if no two configurations of the list are distinguished and the weights of the list sum to 1, each weight is $1/N$, where $N$ is the length of the list. All statements of the file are without axioms. The equal likelihood of distinguishable microstates, equilibrium and the reading "energy is the rate of succession" have no formulas in the file: they are its horizon.

## Highlights

- Under the premise "if $w(a) \neq w(b)$, then $D(a,b)$" undistinguished configurations have equal weights: $\neg D(a,b)$ gives $w(a) = w(b)$. This is the contrapositive of the premise, without axioms: the equality of rational numbers is decidable. The type of configurations, the relation and the weights are arbitrary: `indifference_from_L4`.
- The premise and indifference are one statement in two forms. Under the premise that the relation "distinguished" is decidable (for all $a$, $b$ it holds that $D(a,b) \vee \neg D(a,b)$) the premise about weights and indifference are equivalent: `reason_premise_iff_indifference`. In the general case indifference gives the premise up to a double negation: if $w(a) \neq w(b)$, then $\neg\neg D(a,b)$ — `indifference_gives_reason_up_to_double_negation`.
- The premise is a condition on the weights: in a model of two configurations there exist a relation "distinguished" and weights for which it fails (the proof exhibits a relation that distinguishes nothing and the weights 1 and 0) — `reason_premise_can_fail`.
- Normalization as one formula: for a positive integer $k$ and a rational $w$, $k \cdot w = 1$ gives $w = 1/k$ — `equipartition_value`; the case $k = 2$ is written separately — `equipartition_value_2`. This is the arithmetic of one number $w$; the sum of weights over a list is introduced by the next item.
- The sum of weights over a finite list of configurations is `total_weight`. If the weight of every configuration of the list equals $w$, the sum equals $N \cdot w$, where $N$ is the length of the list: `total_of_equal_weights`.
- The two halves are joined: under the premise about weights, if no two configurations of a finite list are distinguished and the sum of the weights of the list equals 1, the weight of every configuration of the list equals $1/N$, where $N$ is the length of the list (a repeated configuration enters the sum and the length as many times as it stands in the list) — `equipartition_of_undistinguished`. Without axioms.

## Difference from ZFC

In the usual exposition the principle of indifference (Laplace, Jaynes), also known as the principle of insufficient reason, is taken as a separate postulate: alternatives with no ground to choose between them are assigned equal probabilities; in statistical mechanics the equal likelihood of microstates is likewise taken as a postulate. In measure theory over ZFC the uniform measure on a finite set is one of the definitions, and the question of its ground lies outside the formalism. Here the equality of weights is a consequence of an explicitly named premise about weights, and the way back is measured by formulas: equivalence for a decidable relation "distinguished", a double negation in the general case. Classical logic gives the contrapositive in one step; here it is obtained without axioms — through the decidability of the equality of rational numbers. The weights are rational numbers, the list is finite, and the value $1/N$ is the arithmetic of rational numbers. In content the principle is classical.

## Uniqueness

Score 2 of 5, kind — new framing: an unusual formalization of a known principle.

New in the corpus: the principle of indifference is written as the contrapositive of an explicit premise about weights, which the text of the file reads as the law of sufficient reason L4 for weights; the derivation uses no axioms. The relation between the premise and indifference is measured by formulas — equivalence for a decidable relation "distinguished", a double negation in the general case, an example of weights for which the premise fails. The qualitative half (equal weights) and the quantitative one (the value $1/N$) are joined by one theorem about a finite list. That the premise is the law L4 of the project is the reading of the text: this law does not enter the formulas of the file.

From the classics: the principle of indifference, or of insufficient reason (Laplace, Jaynes), and the equipartition of statistical mechanics; the value $1/N$ for equal weights with sum 1 is arithmetic. The proofs are short.

Place in the digest of results: the file stands in the list of files of record H78 (the arrow of time: a layered register) — the layer of the Boltzmann bridge, equipartition.
