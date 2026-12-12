# Меню разделов сайта — файлы menu.json для nav.js

Решение автора 13-А (08.12.2026): данные левого меню раздела «Математика» собирает наш генератор, а `nav.js`
темы один раз учится их читать. Дальше дерево направлений и том меняются только в этом файле — код темы не
трогается. Решения 15-А и 18-А: меню строится по дереву направлений (`taxonomy.yaml`), том в меню — введение и
части I–XX одним списком, без групп.

Слово автора 09.12.2026 (36–37-А): так же устроены меню раздела «Логика» (`/logic/`) и общей базы формализации
(`/db/`; до 09.12 база стояла на `/math/db/`). Какие разделы с меню и где их файлы — список `/menus.json`: по нему
`nav.js` узнаёт, какое меню у страницы. Новый раздел — новая строка в списке; код темы не меняется.

Слово автора 09.12.2026 («теперь шаг за шагом остальные направления»): так же вынесены на свои разделы остальные
направления — «Метафизика» (`/metaphysics/`), «Теория Систем» (`/theory-of-systems/`), «Эпистемология»
(`/epistemology/`; в ней и «Чего нет, и быть не может»), «Этика» (`/ethics/`), «Архитектура Рассуждения»
(`/architecture-of-reasoning/`), «Социальные Системы» (`/social-systems/`). В списке разделов — девять строк.

Два меню на странице раздела (решение автора 1): **сверху** — общее меню сайта, как сейчас (`menu.js`, без
изменений); **слева** — меню раздела из его файла.

## Где файлы

| файл | адрес | собирает (копия сайта Quartz) | из чего |
|---|---|---|---|
| `content/menus.json` | **`/menus.json`** | `node tools/math/branch.cjs build` | список разделов (`tools/math/branches.cjs`) |
| `content/math/menu.json` | **`/math/menu.json`** | `node tools/math/topics.cjs build` | `site/math/taxonomy.yaml`, том `content/math/Том Математика` |
| `content/<раздел>/menu.json` | **`/<раздел>/menu.json`** | `node tools/math/branch.cjs build` | `site/<раздел>/taxonomy.yaml`, страницы `content/<раздел>`; разделы `logic`, `metaphysics`, `theory-of-systems`, `epistemology`, `ethics`, `architecture-of-reasoning`, `social-systems` |
| `content/db/menu.json` | **`/db/menu.json`** | `node tools/math/math-cards.cjs build` | дерево направлений, срез «Логики», папки кода |

- Quartz кладёт файлы как есть. Адреса прода в меню — по таблице `regulus_app/scripts/slugs_en.tsv`.
- Один файл на оба языка: английские страницы берут те же файлы (`/math/menu.json`, не `/en/math/menu.json`).
- Где файлы встанут в выкладке прода — решается вместе с выкладкой разделов; адреса для `nav.js` — те же.

## Список разделов `section-menus/1`

```json
{
  "format": "section-menus/1",
  "source": "…", "note": "…",
  "sections": [
    { "section": "math", "ru": "Математика", "en": "Mathematics", "prefix": "/math", "prefix_en": "/en/math", "menu": "/math/menu.json" },
    { "section": "logic", "ru": "Логика", "en": "Logic", "prefix": "/logic", "prefix_en": "/en/logic", "menu": "/logic/menu.json" },
    { "section": "metaphysics", "ru": "Метафизика", "en": "Metaphysics", "prefix": "/metaphysics", "prefix_en": "/en/metaphysics", "menu": "/metaphysics/menu.json" },
    { "section": "theory-of-systems", "ru": "Теория Систем", "en": "Theory of Systems", "prefix": "/theory-of-systems", "prefix_en": "/en/theory-of-systems", "menu": "/theory-of-systems/menu.json" },
    { "section": "epistemology", "ru": "Эпистемология", "en": "Epistemology", "prefix": "/epistemology", "prefix_en": "/en/epistemology", "menu": "/epistemology/menu.json" },
    { "section": "ethics", "ru": "Этика", "en": "Ethics", "prefix": "/ethics", "prefix_en": "/en/ethics", "menu": "/ethics/menu.json" },
    { "section": "architecture-of-reasoning", "ru": "Архитектура Рассуждения", "en": "Architecture of Reasoning", "prefix": "/architecture-of-reasoning", "prefix_en": "/en/architecture-of-reasoning", "menu": "/architecture-of-reasoning/menu.json" },
    { "section": "social-systems", "ru": "Социальные Системы", "en": "Social Systems", "prefix": "/social-systems", "prefix_en": "/en/social-systems", "menu": "/social-systems/menu.json" },
    { "section": "db", "ru": "База формализации", "en": "Formalization database", "prefix": "/db", "prefix_en": "/en/db", "menu": "/db/menu.json" }
  ]
}
```

Страница раздела — та, чей путь (без `/` в конце) равен `prefix` (у английской страницы — `prefix_en`) или
начинается с `prefix + "/"`. Адреса разделов — латиницей, на проде и в DEV одни и те же.

## Формат `section-menu/1`

```json
{
  "format": "section-menu/1",
  "section": "math",
  "source": "…", "note": "…",
  "title": { "ru": "Математика", "en": "Mathematics" },
  "url": "/math",
  "url_en": "/en/math",
  "groups": [
    { "id": "overview",   "ru": "Обзор раздела",        "en": "Section overview",          "url": "/math",    "url_en": "/en/math" },
    { "id": "branches",   "ru": "Направления",          "en": "Branches of mathematics",   "url": null,       "url_en": null,
      "items": [
        { "ru": "Основания математики", "en": "Foundations of Mathematics",
          "url": "/math/foundations", "url_en": "/en/math/foundations",
          "items": [
            { "ru": "Логика", "en": "Logic", "url": "/math/foundations/logic", "url_en": "/en/math/foundations/logic" }
          ] }
      ] },
    { "id": "volume",     "ru": "Том «Математика»",     "en": "The volume “Mathematics”",
      "url": "/math#tom-matematika", "url_en": "/en/math#the-volume-mathematics", "url_dev": "/math#том-математика",
      "items": [
        { "ru": "Методологическое введение", "en": "Methodological Introduction",
          "url": "/math/volume/00-methodological-introduction", "url_en": "/en/math/volume/00-methodological-introduction",
          "url_dev": "/math/том-математика/00-методологическое-введение" },
        { "ru": "I. Перво-различие и законы логики", "en": "I. The First Distinction and the Laws of Logic",
          "url": "/math/volume/01-first-distinction-and-laws-of-logic", "url_en": "/en/math/volume/01-first-distinction-and-laws-of-logic",
          "url_dev": "…",
          "items": [ { "ru": "1. Первоначало: A = ∃", "en": "1. The First Principle: A = ∃", "url": "…", "url_en": "…", "url_dev": "…" } ] }
      ] },
    { "id": "db",         "ru": "База формализации",    "en": "Formalization database",    "url": "/db/math", "url_en": "/en/db/math" },
    { "id": "highlights", "ru": "Избранные результаты", "en": "Selected results",          "url": "/math/results", "url_en": "/en/math/results" }
  ]
}
```

Пункт меню — один и тот же вид на любом уровне и в любом разделе:

| поле | что в нём |
|---|---|
| `ru`, `en` | подпись на языке страницы; словарь `EN` в `menu.js` не нужен — перевод в самом пункте |
| `url` | адрес русской страницы **на проде**: как у `web_translit.py` — транслит и `slugs_en.tsv` по сегментам пути, якорь — только транслит; без косой черты в конце |
| `url_en` | адрес английской страницы, уже с `/en`; `link()` и `EN_PATH` к нему не применять |
| `url_dev` | адрес русской страницы **в копии DEV** (кириллица, как у Quartz); есть, только когда отличается от `url`. Им рисует дерево наш скрипт в DEV (решение 31-А); `nav.js` его **не читает** |
| `items` | вложенные пункты (необязательно) |

- `url: null` — заголовок без страницы (группа «Направления» у «Математики», «Законы Логики» у «Логики»,
  «Системы» у «Социальных Систем», «Папки кода» у базы): подпись, не ссылка.
- `url_en: null` у пункта с `url` — английской страницы нет: на английской странице вести на русскую
  (`hreflang="ru" data-router-ignore`, как `link()` делает для `NO_EN`). Сейчас таких пунктов нет.
- Глубина — не больше трёх уровней. «Математика»: группа → направление → тема (тема — своя страница
  `/math/<направление>/<тема>`), группа → часть тома → глава. «Логика»: группа → пункт (обзор и его разделы
  якорями; пять законов; срез базы по законам). База: группа → направление → тема, группа → папка → подпапка.
  «Архитектура Рассуждения»: группа → пункт → подпункт (каталог ошибок → тип → группа внутри типа: 1.A, 2.1 …).
- Группы. «Математика»: `overview`, `branches`, `volume`, `db` (направления базы — `/db/math`), `highlights`.
  «Логика» (слово автора 37-А): `overview` (`/logic` и 12 разделов обзора якорями), `laws` (Тождество,
  Непротиворечие, Исключённое третье, Достаточное основание, Порядок), `philosophy`, `db` (срез базы по законам —
  `/db/logic` и шесть его страниц). База: `home` (`/db`), `math` (направления), `logic` (срез по законам),
  `folders` (папки кода).
  «Метафизика», «Теория Систем», «Этика»: `overview` (страница и её разделы якорями). «Эпистемология»: `overview`,
  `truth`, `objectivity`, `intuition`, `what-is-not` (четыре страницы — пункты-ссылки). «Архитектура Рассуждения»:
  `overview`, `prologue`, `question`, `domains` (страница «Домены» и шесть доменов), `fallacies` (каталог ошибок,
  пять типов, у типов — их группы), `paradoxes` (каталог парадоксов и три вида). «Социальные Системы»: `overview`,
  `systems` (заголовок без страницы и шесть систем). Карточки ошибок и парадоксов в меню не входят.
- `id` есть только у групп и не меняется: по нему можно стилизовать или раскрыть группу. Набор групп и их
  порядок задаёт генератор.
- Поля сверх описанных `nav.js` пропускает. Несовместимая перемена формата меняет `format`
  (`section-menu/2`, `section-menus/2`); новые необязательные поля его не меняют.

## Как показывать (предложение)

1. Раздел страницы — по списку `/menus.json` (`prefix`, `prefix_en`; список берётся один раз за сессию). Для
   страницы раздела `nav.js` один раз за сессию берёт его меню (`menu`; `fetch`, результат — в переменную) и
   строит меню там же, где `ensureCorpus()` ставит «В этом корпусе»: вверху `.right.sidebar`, над оглавлением
   страницы (в раскладке темы это левая колонка; родную `.left.sidebar` Quartz тема прячет — меню, поставленное
   туда, на проде не видно). На событие `nav` роутера Quartz — пересобирает (раздел мог смениться).
2. Язык: `IS_EN ? (e.en || e.ru) : e.ru`; адрес: `IS_EN ? (e.url_en || e.url) : e.url`.
3. Текущий пункт: адрес страницы без `/` в конце и без якоря сравнивается с адресом пункта без якоря (`url` или
   `url_en` по языку). У хаба несколько пунктов (обзор раздела и его разделы — якоря хаба): пункт с якорем —
   текущий, только если его якорь совпал с якорем адреса; иначе текущий — пункт без якоря. Страницы нет в меню
   (карточка базы `/db/src/…`, карточка ошибки или парадокса) — текущим считается ближайший пункт по началу
   адреса (папка кода; тип ошибки или вид парадокса).
   Группа и пункт, где стоит страница, раскрыты; остальные — свёрнуты (`<details>`).
4. Если удобнее переиспользовать `corpusHTML`: группа → `col` (`h` — подпись группы), её пункты →
   `items: [[подпись, адрес]]`; но подписи и адреса тогда надо брать по языку из пункта, а не через `t()` и
   `link()`, и третий уровень (темы, главы, подпапки) в двухуровневые `cols` не входит. Свой небольшой построитель
   на этих файлах проще.

**В DEV эти меню уже есть** (решения 31-А и 37-А): их рисует наш `math-cards.js` (`tools/math/client/math-cards.js`,
функции `smSection` и `initMenu`) — в левой колонке Quartz под «Проводником» (общее меню по сайту — вверху, меню
раздела — под ним, как на проде: вверху полоса темы, слева меню раздела), по полю `url_dev`. Правила пунктов
1–3 выше там выполнены; это рабочий образец. Скрипт рисует дерево, только где нет слоя темы (`#lib-hdr`,
`#lib-corpus`, `window.HSMenu` или тег `/theme/nav.js` в `head`), поэтому на проде он молчит и меню остаётся
одно — то, что нарисует `nav.js`.

Набросок построителя (для понимания формата; код темы пишет и держит Алег):

```js
// упрощено: якорные пункты хаба и «ближайший пункт по началу адреса» (п. 3) здесь не разобраны — их см. в initMenu
function sectionOf(list, path, isEn) {
  var here = String(path).replace(/\/+$/, "") || "/";
  return list.sections.filter(function (s) {
    var p = isEn ? s.prefix_en : s.prefix;
    return here === p || here.indexOf(p + "/") === 0;
  })[0] || null;
}
function sectionMenuHTML(menu, path, isEn) {
  var here = String(path).replace(/\/+$/, "") || "/";
  var label = function (e) { return isEn ? (e.en || e.ru) : e.ru; };
  var href = function (e) { return isEn ? (e.url_en || e.url) : e.url; };
  var bare = function (u) { return u ? u.split("#")[0] : null; };
  var hasHere = function (e) { return bare(href(e)) === here || (e.items || []).some(hasHere); };
  var item = function (e) {
    var u = href(e);
    var a = u ? '<a href="' + esc(u) + '"' + (bare(u) === here ? ' class="on"' : "") + ">" + esc(label(e)) + "</a>"
              : "<span>" + esc(label(e)) + "</span>";
    if (!e.items) return "<li>" + a + "</li>";
    return "<li><details" + (hasHere(e) ? " open" : "") + "><summary>" + a + "</summary><ul>" +
      e.items.map(item).join("") + "</ul></details></li>";
  };
  return '<nav class="sm" data-section="' + esc(menu.section) + '"><ul>' + menu.groups.map(item).join("") + "</ul></nav>";
}
```
