---
file: "src/foundation/RecordingFromP4.v"
status: audited
title: "Как сохраняется история выборов при сильном прочтении принципа P4"
title_en: "How the strong reading of P4 preserves the history of choices"
summary: "Каждый шаг дописывает один двоичный выбор в конец списка. После любого
  конечного числа шагов прежняя запись в точности совпадает с началом новой. По
  результату одного шага можно однозначно определить и прежнюю запись, и
  последний выбор."
summary_en: "Each step appends one binary choice to a list. After any finite
  number of steps, the old record is still the exact beginning of the new one.
  The result of a single step determines both the previous record and the last
  choice."
tags: []
key:
  [
    actualize_adds_one_entry,
    past_is_beginning_of_present,
    past_stays_beginning_at_all_later_stages,
    actualize_loses_nothing,
    actualize_encodes_choice,
    forgetting_not_actualization,
    recording_from_p4
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "GPT-6 (Codex)", "Claude Fable 5.2" ]
  blob: "7f5c082e4c85dde7a0f568c25a95b447a6ded8f8"
---

<!-- Строка заголовка в коде: the user's challenge, confirmed: irreversibility DOES generate conservation of the
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Как узнать по нынешней записи, какие выборы были сделаны раньше? Пусть история начинается с двух выборов $(1,0)$. Следующий шаг даёт $(1,0,0)$ или $(1,0,1)$. В обоих случаях первые две позиции хранят прежнюю запись, а последняя показывает, какую ветвь выбрали на этом шаге.

При сильном прочтении принципа P4 необратимость актуализации означает, что содержание каждого сделанного различения сохраняется. Файл задаёт эту модель двумя определениями. Актуальное состояние (`actual`) — конечный список двоичных выборов. Актуализация (`actualize`) дописывает один выбор в конец списка. Из этого правила следует сохранение записи на всех последующих шагах. Обоснование самого прочтения P4 дано в тексте файла. Все доказательства в файле — без аксиом.

## Главное

- Один шаг увеличивает длину записи ровно на единицу. Если прежний список непуст, его первый элемент остаётся первым — `actualize_adds_one_entry` и `actualize_keeps_oldest`.
- Если до шага в записи было $n$ выборов, то первые $n$ выборов после шага в точности воспроизводят прежнюю запись — `past_is_beginning_of_present`.
- Любая конечная серия шагов равносильна дописыванию всего списка новых выборов за один раз. Поэтому прежняя запись остаётся началом каждой последующей — `actualize_many_is_append` и `past_stays_beginning_at_all_later_stages`.
- Если два шага дали один и тот же результат, у них совпадают и исходные записи, и добавленные выборы. В частности, две ветви из одной записи ведут к разным результатам — `actualize_loses_nothing` и `actualize_encodes_choice`.
- Если запись $b$ не начинается с полного списка прежних выборов $a$, никакой выбор за один шаг не переводит $a$ в $b$. Утверждение `forgetting_not_actualization` входит в свод свойств одного шага `recording_from_p4`.

## Разница с ZFC

Математическое содержание стандартно. Те же свойства конечных списков доказываются в ZFC. Здесь достаточно индукции по списку новых выборов и обычных свойств соединения списков.

## Уникальность

Оценка — 3 из 5, вид — новая рамка.

Вклад файла в корпус — формальная запись сильного прочтения P4. Правило дописывания задаёт модель, а сохранность всей прежней записи при любом конечном продолжении и однозначность предыдущего состояния доказаны в рамках этой модели. Сравнение с прочтением P4, при котором учитывается только число шагов, автор проводит в комментариях.

Из классики взяты свойства конечных списков и их начальных отрезков. В своде результатов H78 о стреле времени файл обосновывает сохранение записи в этой модели. Переход от записи к физической энтропии — горизонт этого файла.

## About the file

How can we tell from the current record which choices were made earlier? Suppose a history begins with the two choices $(1,0)$. The next step gives either $(1,0,0)$ or $(1,0,1)$. In both cases the first two positions preserve the earlier record, and the last position tells us which branch was chosen at this step.

On the strong reading of principle P4, the irreversibility of actualization means that the content of each distinction made is preserved. The file specifies this model through two definitions. The actual state (`actual`) is a finite list of binary choices. Actualization (`actualize`) appends one choice to the list. From this rule the file proves that the record persists at all later stages. The author gives the argument for this reading of P4 in the accompanying text. All proofs in the file are free of axioms.

## Highlights

- One step increases the length of the record by exactly one. If the previous list is nonempty, its first element remains first — `actualize_adds_one_entry` and `actualize_keeps_oldest`.
- If the record contained $n$ choices before the step, the first $n$ choices after the step reproduce the previous record exactly — `past_is_beginning_of_present`.
- Any finite series of steps is equivalent to appending the entire list of new choices at once. The earlier record therefore remains a prefix of every later record — `actualize_many_is_append` and `past_stays_beginning_at_all_later_stages`.
- If two steps yield the same result, both the starting records and the appended choices agree. In particular, the two branches from the same record lead to different results — `actualize_loses_nothing` and `actualize_encodes_choice`.
- If record $b$ does not begin with the full list of previous choices $a$, no choice can take $a$ to $b$ in one step. The theorem `forgetting_not_actualization` is part of the collection of single-step properties `recording_from_p4`.

## Difference from ZFC

The mathematical content is standard. The same properties of finite lists can be proved in ZFC. Here induction on the list of new choices and the usual properties of list concatenation suffice.

## Uniqueness

Rating — 3 out of 5. Kind — new framing.

The file contributes a formal model of the strong reading of P4 to the corpus. The rule for appending a choice defines the model. The file then proves that the entire earlier record survives any finite continuation and that the result of a step determines the previous state unambiguously. In the comments the author compares this reading with one that tracks only the number of steps.

The classical ingredients are the properties of finite lists and their prefixes. In entry H78 on the arrow of time, the file establishes the preservation of records in this model. A proof linking the model to physical entropy remains on the research horizon.
