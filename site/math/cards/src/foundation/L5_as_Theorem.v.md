---
file: "src/foundation/L5_as_Theorem.v"
status: audited
title: "Сохранение формы в историях различений: что доказано с посылкой роста и
  без неё"
title_en: "Preservation of form in distinction histories: what is proved with
  the premise of growth and without it"
summary: "История различений — правило, дающее на каждом шаге конечное дерево.
  Во всякой истории раннее дерево вложено в более позднее и есть монотонная
  под-история: теорема Крускала. Сохранение на каждом шаге остаётся посылкой:
  предъявлена история с монотонной под-историей и потерей формы на шаге."
summary_en: "A distinction history is a rule giving a finite tree at every step.
  In every history an earlier tree embeds into a later one and a monotone
  sub-history exists: Kruskal's theorem. Preservation at every step stays a
  premise: a history with a monotone sub-history that loses form at a step is
  shown."
tags: []
key:
  [
    preservation_pair_any_history,
    any_history_has_monotone_subsequence,
    growing_history_has_monotone_subsequence,
    preservation_pair_any_chains,
    preservation_pair_depth_le1,
    subsequence_does_not_give_every_step
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-10"
  models: [ "Claude Fable 5.2" ]
  blob: "528ca05dc11c9731c6d27e9e2b82a8d4237bc1e6"
---

<!-- Строка заголовка в коде: Preservation in distinction histories: what is proved
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос, что доказано о сохранении в истории различений. История различений здесь — правило, которое каждому номеру шага ставит в соответствие конечное дерево; дерево читается как состояние различений, сделанных к этому шагу. Деревья без меток, поэтому вложение сравнивает форму: форма более раннего дерева встречается внутри более позднего. Чтение, которому служит файл, — сторона закона порядка L5 о сохранении («сделанное различение остаётся различённым»); формулы файла говорят о вложении форм. Связь с выбором под-истории (L5-Resolution) и вывод конечности из порядка формул в этом файле не имеют: это его горизонт.

Ход — три ступени и один пример. При посылке роста (дерево каждого шага вложено в дерево следующего) монотонная под-история есть, и посылка сама есть сохранение на каждом шаге. Без посылки роста и без аксиом пара «раннее вложено в позднее» найдена во всякой истории из цепочек, из развилок, из деревьев глубины не больше единицы. Общий случай — теорема Крускала, взятая из файла `settheory/KruskalTheorem.v`: пара есть во всякой истории конечных деревьев (цена — исключённое третье), и всякая история имеет монотонную под-историю (исключённое третье и извлечение свидетеля). Пример закрепляет границу: предъявлена история, которая имеет монотонную под-историю и теряет форму на каждом чётном шаге; сохранение на каждом шаге остаётся посылкой.

## Главное

- Во всякой истории конечных деревьев есть шаги $i < j$, при которых дерево шага $i$ вложено в дерево шага $j$. Посылок нет; цена — исключённое третье. Это теорема Крускала, взятая из `settheory/KruskalTheorem.v`: `preservation_pair_any_history`.
- Всякая история имеет монотонную под-историю — строго возрастающие номера шагов, вдоль которых каждое дерево вложено в следующее. Под-история выдаётся функцией; цена — исключённое третье и извлечение свидетеля: `any_history_has_monotone_subsequence`.
- При посылке роста (дерево шага $k$ вложено в дерево шага $k+1$ при каждом $k$) история имеет монотонную под-историю; без аксиом. Посылка сама есть сохранение на каждом шаге: `growing_history_has_monotone_subsequence`. Три случая с посылкой — растущая история; история, где дерево шага $k$ есть цепочка длины $k$; история, где дерево шага $k$ есть развилка с $k$ листьями, — собраны в `l5_as_theorem_synthesis`.
- Без посылки роста и без аксиом: при посылке, что каждое дерево истории — цепочка (длины идут в любом порядке), в истории есть пара «раннее вложено в позднее» — `preservation_pair_any_chains`; то же для развилок — `preservation_pair_any_forks`; то же при посылке, что каждое дерево — лист или узел, все потомки которого листья, — `preservation_pair_depth_le1`.
- Существует история, которая имеет монотонную под-историю и теряет форму на шаге: узел с одним листом на чётных шагах, лист на нечётных. На каждом чётном шаге дерево шага не вложено в дерево следующего — `back_and_forth_loses_at_even_steps`; монотонная под-история у этой истории есть — `back_and_forth_has_monotone_subsequence`; итог, без аксиом, — `subsequence_does_not_give_every_step`.
- Из монотонной под-истории получается пара шагов $i < j$ с вложением: `monotone_gives_pair`.

## Разница с ZFC

Содержание общего случая классическое: теорема Крускала (1960) — конечные деревья вполне квазиупорядочены вложением. В привычном построении история деревьев — завершённая бесконечная последовательность, а доказательство через минимальную плохую последовательность (Нэш-Уильямс, 1963) обычно излагают с зависимым выбором. Здесь история задана правилом «шаг → конечное дерево», а цена каждого утверждения названа по компилятору: пара шагов — исключённое третье; под-история, выданная функцией, — исключённое третье и извлечение свидетеля; случаи цепочек, развилок и деревьев глубины не больше единицы — без аксиом. Сверх классической формулировки файл разделяет два утверждения: сохранение вдоль под-истории (теорема) и сохранение на каждом шаге (посылка) — и закрепляет их различие примером.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известный результат прочитан в строе E/R/R.

Новое в корпусе: теорема Крускала прочитана как утверждение о сохранении в истории различений. Сохранение вдоль под-истории — теорема для всякой истории конечных деревьев; сохранение на каждом шаге отделено от него и оставлено посылкой, различие закреплено примером истории. Цена каждого утверждения названа по компилятору.

Из классики: теорема Крускала о деревьях (1960) — конечные деревья вполне квазиупорядочены гомеоморфным вложением; её общий случай приходит в файл из `settheory/KruskalTheorem.v`. Случаи цепочек, развилок и деревьев глубины не больше единицы — стандартные следствия порядка на натуральных числах.

## About the file

The file answers the question of what is proved about preservation in a history of distinctions. A distinction history here is a rule that assigns a finite tree to every step number; a tree is read as the state of the distinctions made by that step. The trees carry no labels, so the embedding compares form: the form of an earlier tree occurs inside a later one. The reading the file serves is the preservation side of the law of order L5 ("what has been distinguished stays distinguished"); the formulas of the file speak of the embedding of forms. The link to the selection of a sub-history (L5-Resolution) and the derivation of finiteness from order have no formulas in this file: they are its horizon.

The course is three stages and one example. With the premise of growth (the tree of every step embeds into the tree of the next) a monotone sub-history exists, and the premise itself is preservation at every step. With no premise of growth and without axioms, a pair "earlier embeds into later" is found in every history of chains, of forks, of trees of depth at most one. The general case is Kruskal's theorem, taken from the file `settheory/KruskalTheorem.v`: the pair exists in every history of finite trees (price: excluded middle), and every history has a monotone sub-history (excluded middle and witness extraction). The example fixes the boundary: a history is exhibited that has a monotone sub-history and loses form at every even step; preservation at every step stays a premise.

## Highlights

- In every history of finite trees there are steps $i < j$ such that the tree of step $i$ embeds into the tree of step $j$. There are no premises; the price is excluded middle. This is Kruskal's theorem, taken from `settheory/KruskalTheorem.v`: `preservation_pair_any_history`.
- Every history has a monotone sub-history — strictly increasing step numbers along which every tree embeds into the next. The sub-history is handed over as a function; the price is excluded middle and witness extraction: `any_history_has_monotone_subsequence`.
- With the premise of growth (the tree of step $k$ embeds into the tree of step $k+1$ for every $k$) the history has a monotone sub-history; without axioms. The premise itself is preservation at every step: `growing_history_has_monotone_subsequence`. Three cases with a premise — a growing history; the history whose tree at step $k$ is the chain of length $k$; the history whose tree at step $k$ is the fork with $k$ leaves — are collected in `l5_as_theorem_synthesis`.
- With no premise of growth and without axioms: with the premise that every tree of the history is a chain (the lengths come in any order), the history contains a pair "earlier embeds into later" — `preservation_pair_any_chains`; the same for forks — `preservation_pair_any_forks`; the same with the premise that every tree is a leaf or a node all of whose children are leaves — `preservation_pair_depth_le1`.
- There exists a history that has a monotone sub-history and loses form at a step: a node with one leaf at the even steps, a leaf at the odd ones. At every even step the tree of the step does not embed into the tree of the next — `back_and_forth_loses_at_even_steps`; this history does have a monotone sub-history — `back_and_forth_has_monotone_subsequence`; the result, without axioms, is `subsequence_does_not_give_every_step`.
- A monotone sub-history yields a pair of steps $i < j$ with an embedding: `monotone_gives_pair`.

## Difference from ZFC

The content of the general case is classical: Kruskal's theorem (1960) — finite trees are well-quasi-ordered under embedding. In the usual construction a history of trees is a completed infinite sequence, and the proof through a minimal bad sequence (Nash-Williams, 1963) is usually presented with dependent choice. Here a history is given by the rule "step → finite tree", and the price of every statement is named by the compiler: the pair of steps — excluded middle; the sub-history handed over as a function — excluded middle and witness extraction; the cases of chains, forks and trees of depth at most one — without axioms. Beyond the classical statement the file separates two claims: preservation along a sub-history (a theorem) and preservation at every step (a premise) — and fixes their difference by an example.

## Uniqueness

Score 3 of 5, kind — new framing: a known result read in the E/R/R order.

New in the corpus: Kruskal's theorem is read as a statement about preservation in a history of distinctions. Preservation along a sub-history is a theorem for every history of finite trees; preservation at every step is separated from it and left as a premise, and the difference is fixed by an example of a history. The price of every statement is named by the compiler.

From the classics: Kruskal's tree theorem (1960) — finite trees are well-quasi-ordered under homeomorphic embedding; its general case comes into the file from `settheory/KruskalTheorem.v`. The cases of chains, forks and trees of depth at most one are standard consequences of the order on the natural numbers.
