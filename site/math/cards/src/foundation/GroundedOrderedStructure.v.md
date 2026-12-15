---
file: "src/foundation/GroundedOrderedStructure.v"
status: audited
title: "Требования мета-пары (L4 и L5) к тому, чем она правит: свойства
  фундированного отношения «стоит на»"
title_en: "The demands of the meta-pair (L4 and L5) on what it governs:
  properties of a well-founded stands-on relation"
summary: "Достаточное Основание и Порядок записаны одним отношением: «y стоит на
  x». При одной посылке, фундированности отношения, доказано: ничто не стоит на
  себе, циклов любой длины нет, концы ребра различны, спуск конечен. Формул
  законов тождества и непротиворечия в файле нет. Без аксиом."
summary_en: "Sufficient Ground and Order are written as one relation: y stands
  on x. With one premise, its well-foundedness, it is proved: nothing stands on
  itself, no cycles of any length, the ends of an edge are distinct, descent is
  finite. No formulas of the laws of identity and non-contradiction. No axioms."
tags: []
key:
  [
    meta_pair_demands,
    no_self_ground,
    no_mediated_cycle,
    identity_cannot_cross_edges,
    no_infinite_descent,
    ground_neq_iff_no_self_ground,
    identity_cannot_cross_edges_of_irreflexive
  ]
uniqueness: { score: 2, kind: methods }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "a67b002bdcc310854f2d023ae063ca54d795cda2"
---

<!-- Строка заголовка в коде: Identity & Non-Contradiction as demands of the meta-pair (L4+L5)
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл написан к вопросу из книги «Архитектура Размышления»: можно ли получить Тождество и Непротиворечие из мета-пары законов — Достаточного Основания (L4) и Порядка (L5). Мета-пара записана одним отношением на произвольном носителе: «$y$ стоит на $x$». Отношение несёт два чтения сразу: $x$ — основание для $y$ (сторона L4) и $x$ лежит строго ниже $y$ в иерархии (сторона L5). Посылка одна — фундированность этого отношения; раздельной записи L4 и L5 в ней нет. Из посылки выведены свойства отношения: ничто не стоит на себе, стороны ребра исключают друг друга, циклов нет через любое число посредников, концы каждого ребра различны, всякий спуск по основаниям конечен.

Чтение, под которым написан файл: эти свойства — требования, которые мета-пара предъявляет всему, чем правит; первые три читаются как Непротиворечие на позициях порядка, утверждения о концах ребра — как Тождество. Формулы файла говорят о свойствах фундированного отношения. Формул закона тождества и закона непротиворечия среди утверждений файла нет: равенство принадлежит исчислению до файла, и шапка файла это оговаривает. Файл сам отмеряет, сколько посылки берёт каждое утверждение: утверждениям о концах ребра достаточно одной иррефлексивности; конечность спуска из одного строгого порядка не следует — строгий порядок с бесконечным спуском предъявлен в файле `MetaPairStrength.v`. Все утверждения — без аксиом.

## Главное

- Запись $\mathrm{dep}(x, y)$ читается «$y$ стоит на $x$». При посылке фундированности отношения ничто не стоит на себе: $\neg\,\mathrm{dep}(x, x)$ для каждого $x$ — `no_self_ground`. Стороны ребра исключают друг друга: из $\mathrm{dep}(x, y)$ следует $\neg\,\mathrm{dep}(y, x)$ — `ground_asym`.
- При той же посылке циклов нет и через любое число посредников: транзитивное замыкание отношения иррефлексивно — `no_mediated_cycle`.
- Взято произвольное отношение $\mathrm{ident}$ — кандидат в тождество — со второй посылкой: оно переносит рёбра, то есть из $\mathrm{ident}(x, x')$ и $\mathrm{dep}(x, y)$ следует $\mathrm{dep}(x', y)$. Тогда оно не соединяет концы ребра: из $\mathrm{dep}(x, y)$ следует $\neg\,\mathrm{ident}(x, y)$ — `identity_cannot_cross_edges`. Равенство исчисления эту посылку выполняет, поэтому концы каждого ребра различны: $x \neq y$ — `ground_neq`.
- Спуск конечен: при посылке фундированности нет правила $f$, которое каждому номеру $n$ ставит элемент носителя так, что $\mathrm{dep}(f(n+1), f(n))$ при каждом $n$ — `no_infinite_descent`.
- Сводное утверждение: для любого носителя и любого отношения на нём из одной посылки фундированности следуют вместе пять свойств — иррефлексивность, асимметрия, различие концов ребра, отсутствие циклов через посредников, конечность спуска — `meta_pair_demands`. Контрапозиция первого свойства: отношение, у которого есть петля $\mathrm{dep}(x, x)$, фундированным не является — `cycle_breaks_foundedness`. Посылка выполнима: порядок «меньше» на натуральных числах фундирован (факт стандартной библиотеки), и для него три свойства выписаны отдельно — `levels_no_self`, `levels_asym`, `levels_finite_descent`.
- Сколько посылки берут утверждения о концах ребра. Для любого отношения «концы каждого ребра различны» равносильно «ничто не стоит на себе» — `ground_neq_iff_no_self_ground`. Утверждение об отношении, переносящем рёбра, доказано при посылке одной иррефлексивности, без фундированности, — `identity_cannot_cross_edges_of_irreflexive`.

## Разница с ZFC

Содержание стандартное: иррефлексивность, асимметрия, отсутствие циклов и отсутствие бесконечного спуска — известные следствия фундированности отношения. В теории множеств ZFC фундированность принадлежности — аксиома регулярности обо всём универсуме множеств; фундированность отношения там обычно определяют через минимальный элемент в каждом непустом подмножестве, и следствия выводят от противного. Здесь фундированность — посылка об одном произвольном отношении на произвольном носителе, взятая в индуктивной форме стандартной библиотеки (каждый элемент достижим); следствия получены индукцией вдоль отношения, без аксиом. Спуск записан как правило «номер → элемент носителя», а не как завершённая бесконечная последовательность.

## Уникальность

Оценка 2 из 5, вид — методы: непривычная формализация стандартного содержания.

Новое в корпусе: мета-пара законов — Достаточное Основание и Порядок — записана одним отношением «стоит на» с одной посылкой фундированности, и известные свойства такого отношения собраны как требования мета-пары к тому, чем она правит (`meta_pair_demands`). Файл отделяет чтение от формул: формул закона тождества и закона непротиворечия среди утверждений нет, а утверждениям о концах ребра достаточно одной иррефлексивности (`ground_neq_iff_no_self_ground`, `identity_cannot_cross_edges_of_irreflexive`).

Из классики: иррефлексивность, асимметрия, иррефлексивность транзитивного замыкания и отсутствие бесконечных убывающих цепей — стандартные следствия фундированности отношения. Фундированность транзитивного замыкания и фундированность порядка на натуральных числах взяты из стандартной библиотеки.

## About the file

The file is written to a question from the book "Architecture of Reasoning": can Identity and Non-Contradiction be obtained from the meta-pair of laws — Sufficient Ground (L4) and Order (L5). The meta-pair is written as one relation on an arbitrary carrier: "$y$ stands on $x$". The relation carries two readings at once: $x$ is a ground for $y$ (the L4 side) and $x$ lies strictly below $y$ in the hierarchy (the L5 side). There is one premise — well-foundedness of this relation; L4 and L5 are not stated apart in it. From the premise the properties of the relation are derived: nothing stands on itself, the sides of an edge exclude each other, there are no cycles through any number of links, the ends of every edge are distinct, every descent along grounds is finite.

The reading under which the file is written: these properties are the demands the meta-pair makes on whatever it governs; the first three are read as Non-Contradiction on the positions of the order, the statements about the ends of an edge — as Identity. The formulas of the file speak of the properties of a well-founded relation. The formulas of the law of identity and of the law of non-contradiction are not among the statements of the file: equality belongs to the calculus before the file, and the header of the file says so. The file itself measures how much of the premise every statement takes: for the statements about the ends of an edge irreflexivity alone is enough; finiteness of descent does not follow from a strict order alone — a strict order with infinite descent is exhibited in the file `MetaPairStrength.v`. All statements are without axioms.

## Highlights

- The notation $\mathrm{dep}(x, y)$ reads "$y$ stands on $x$". With the premise of well-foundedness of the relation nothing stands on itself: $\neg\,\mathrm{dep}(x, x)$ for every $x$ — `no_self_ground`. The sides of an edge exclude each other: $\mathrm{dep}(x, y)$ implies $\neg\,\mathrm{dep}(y, x)$ — `ground_asym`.
- With the same premise there are no cycles through any number of links either: the transitive closure of the relation is irreflexive — `no_mediated_cycle`.
- An arbitrary relation $\mathrm{ident}$ — a candidate identity — is taken with a second premise: it carries edges along, that is, $\mathrm{ident}(x, x')$ and $\mathrm{dep}(x, y)$ imply $\mathrm{dep}(x', y)$. Then it does not join the ends of an edge: $\mathrm{dep}(x, y)$ implies $\neg\,\mathrm{ident}(x, y)$ — `identity_cannot_cross_edges`. The equality of the calculus satisfies this premise, so the ends of every edge are distinct: $x \neq y$ — `ground_neq`.
- Descent is finite: with the premise of well-foundedness there is no rule $f$ assigning to every number $n$ an element of the carrier so that $\mathrm{dep}(f(n+1), f(n))$ for every $n$ — `no_infinite_descent`.
- The summary statement: for any carrier and any relation on it, the one premise of well-foundedness yields five properties together — irreflexivity, asymmetry, distinct ends of an edge, no cycles through links, finiteness of descent — `meta_pair_demands`. The contrapositive of the first property: a relation that has a loop $\mathrm{dep}(x, x)$ is not well-founded — `cycle_breaks_foundedness`. The premise is satisfiable: the order "less than" on the natural numbers is well-founded (a fact of the standard library), and three properties are written out for it separately — `levels_no_self`, `levels_asym`, `levels_finite_descent`.
- How much of the premise the statements about the ends of an edge take. For any relation "the ends of every edge are distinct" is equivalent to "nothing stands on itself" — `ground_neq_iff_no_self_ground`. The statement about a relation that carries edges along is proved with the premise of irreflexivity alone, without well-foundedness, — `identity_cannot_cross_edges_of_irreflexive`.

## Difference from ZFC

The content is standard: irreflexivity, asymmetry, the absence of cycles and the absence of infinite descent are known consequences of the well-foundedness of a relation. In ZFC set theory the well-foundedness of membership is the axiom of regularity about the whole universe of sets; the well-foundedness of a relation is usually defined there through a minimal element in every non-empty subset, and the consequences are derived by contradiction. Here well-foundedness is a premise about one arbitrary relation on an arbitrary carrier, taken in the inductive form of the standard library (every element is accessible); the consequences are obtained by induction along the relation, without axioms. Descent is written as a rule "number → element of the carrier", not as a completed infinite sequence.

## Uniqueness

Score 2 of 5, kind — methods: an unusual formalization of standard content.

New in the corpus: the meta-pair of laws — Sufficient Ground and Order — is written as one stands-on relation with one premise of well-foundedness, and the known properties of such a relation are collected as the demands of the meta-pair on what it governs (`meta_pair_demands`). The file separates the reading from the formulas: the formulas of the law of identity and of the law of non-contradiction are not among the statements, and for the statements about the ends of an edge irreflexivity alone is enough (`ground_neq_iff_no_self_ground`, `identity_cannot_cross_edges_of_irreflexive`).

From the classics: irreflexivity, asymmetry, irreflexivity of the transitive closure and the absence of infinite descending chains are standard consequences of the well-foundedness of a relation. The well-foundedness of the transitive closure and the well-foundedness of the order on the natural numbers are taken from the standard library.
