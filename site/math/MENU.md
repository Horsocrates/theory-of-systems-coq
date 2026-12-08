# Меню раздела /math/ — файл menu.json для nav.js

Решение автора 13-А (08.12.2026): данные левого меню раздела «Математика» собирает наш генератор, а `nav.js`
темы один раз учится их читать. Дальше дерево направлений и том меняются только в этом файле — код темы не
трогается. Решения 15-А и 18-А: меню строится по дереву направлений (`taxonomy.yaml`), том в меню — введение и
части I–XX одним списком, без групп.

Два меню на странице раздела (решение автора 1): **сверху** — общее меню сайта, как сейчас (`menu.js`, без
изменений); **слева** — меню раздела из этого файла.

## Где файл

- Собирает: `node tools/math/topics.cjs build` (копия сайта Quartz) из `site/math/taxonomy.yaml`, тома
  `content/math/Том Математика` и таблицы адресов прода `regulus_app/scripts/slugs_en.tsv`.
- Лежит: `content/math/menu.json`; Quartz кладёт его как есть — адрес **`/math/menu.json`**.
- Один файл на оба языка: английские страницы берут тот же `/math/menu.json` (не `/en/math/menu.json`).
- Где файл встанет в выкладке прода — решается вместе с выкладкой раздела; адрес для `nav.js` — тот же.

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
    { "id": "db",         "ru": "База формализации",    "en": "Formalization database",    "url": "/math/db", "url_en": "/en/math/db" },
    { "id": "highlights", "ru": "Избранные результаты", "en": "Selected results",          "url": "/math/results", "url_en": "/en/math/results" }
  ]
}
```

Пункт меню — один и тот же вид на любом уровне:

| поле | что в нём |
|---|---|
| `ru`, `en` | подпись на языке страницы; словарь `EN` в `menu.js` не нужен — перевод в самом пункте |
| `url` | адрес русской страницы **на проде**: как у `web_translit.py` — транслит и `slugs_en.tsv` по сегментам пути, якорь — только транслит; без косой черты в конце |
| `url_en` | адрес английской страницы, уже с `/en`; `link()` и `EN_PATH` к нему не применять |
| `url_dev` | адрес русской страницы **в копии DEV** (кириллица, как у Quartz); есть, только когда отличается от `url`. Им рисует дерево наш скрипт в DEV (решение 31-А); `nav.js` его **не читает** |
| `items` | вложенные пункты (необязательно) |

- `url: null` — заголовок без страницы (группа «Направления»): подпись, не ссылка.
- `url_en: null` у пункта с `url` — английской страницы нет: на английской странице вести на русскую
  (`hreflang="ru" data-router-ignore`, как `link()` делает для `NO_EN`). Сейчас таких пунктов нет.
- Глубина — не больше трёх уровней: группа → направление → тема (тема — своя страница
  `/math/<направление>/<тема>`; у направления без разборки тома тема была бы якорем заголовка на его странице —
  сейчас таких нет); группа → часть тома → глава. Сейчас 5 групп, 12 направлений, 51 тема, 20 частей, 120 глав
  и введение — 209 пунктов.
- `id` есть только у групп и не меняется: по нему можно стилизовать или раскрыть группу. Набор групп и их
  порядок задаёт генератор.
- Поля сверх описанных `nav.js` пропускает. Несовместимая перемена формата меняет `format`
  (`section-menu/2`); новые необязательные поля его не меняют.

## Как показывать (предложение)

1. Страница раздела — адрес `^(/en)?/math(/|$)`. Для неё `nav.js` один раз за сессию берёт `/math/menu.json`
   (`fetch`, результат — в переменную) и строит меню там же, где `ensureCorpus()` ставит «В этом корпусе»: вверху
   `.right.sidebar`, над оглавлением страницы (в раскладке темы это левая колонка; родную `.left.sidebar` Quartz
   тема прячет — меню, поставленное туда, на проде не видно). На событие `nav` роутера Quartz — пересобирает.
2. Язык: `IS_EN ? (e.en || e.ru) : e.ru`; адрес: `IS_EN ? (e.url_en || e.url) : e.url`.
3. Текущий пункт: адрес страницы без `/` в конце и без якоря сравнивается с адресом пункта без якоря (`url` или
   `url_en` по языку). У хаба несколько пунктов (обзор раздела и группа «Том» — якорь хаба): пункт с якорем —
   текущий, только если его якорь совпал с якорем адреса; иначе текущий — пункт без якоря. Страницы нет в меню
   (карточка базы `/math/db/…`) — текущим считается ближайший пункт по началу адреса («База формализации»).
   Группа и направление, где стоит страница, раскрыты; остальные — свёрнуты (`<details>`).
4. Если удобнее переиспользовать `corpusHTML`: группа → `col` (`h` — подпись группы), её пункты →
   `items: [[подпись, адрес]]`; но подписи и адреса тогда надо брать по языку из пункта, а не через `t()` и
   `link()`, и третий уровень (темы, главы) в двухуровневые `cols` не входит. Свой небольшой построитель на
   этом файле проще.

**В DEV это меню уже есть** (решение 31-А): его рисует наш `math-cards.js` (`tools/math/client/math-cards.js`,
функция `initMenu`) — в левой колонке Quartz над «Проводником», по полю `url_dev`. Правила пунктов 2–3 выше там
выполнены; это рабочий образец. Скрипт рисует дерево, только где нет слоя темы (`#lib-hdr`, `#lib-corpus`,
`window.HSMenu` или тег `/theme/nav.js` в `head`), поэтому на проде он молчит и меню остаётся одно — то, что
нарисует `nav.js`.

Набросок построителя (для понимания формата; код темы пишет и держит Алег):

```js
// упрощено: якорные пункты хаба и «ближайший пункт по началу адреса» (п. 3) здесь не разобраны — их см. в initMenu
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
