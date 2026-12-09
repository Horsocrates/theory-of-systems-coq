// math-cards.js — база формализации (/db/, общая для разделов сайта): код файла с GitHub (подсветка Rocq, проверка
// версии), дерево зависимостей, поиск по базе, строка навигации по разделам страницы (toc.cjs), дерево раздела в DEV
// (меню раздела по списку /menus.json — там, где нет слоя темы). Стоит элементом <script src> на страницах базы
// (tools/math/math-cards.cjs), направлений и тем (topics.cjs) — в конце статьи; в собранной странице page-nav.cjs
// ставит его за #quartz-body на всех страницах разделов с меню и базы, и на хабах, главах тома, страницах законов. При переходах SPA (micromorph)
// элемент либо создаётся заново и выполняется — тогда сразу init(), — либо остаётся прежним; на этот случай init()
// повторяется на событие Quartz «nav». Готовые блоки помечены data-mc-ready и не трогаются.
(function () {
  'use strict';
  if (window.MathCards) { window.MathCards.init(); return; }

  var DB = 'db/';
  var REG_URL = '/' + DB + 'assets/registry.json';
  var NAMES_URL = '/' + DB + 'assets/names.json';
  var T = {
    ru: {
      loading: 'Код загружается из репозитория…',
      failed: 'Код не загрузился.',
      failedLong: 'GitHub не ответил. Файл можно открыть напрямую:',
      same: function (v) { return 'Код совпадает с версией ' + v + ' — по ней собрана эта страница.'; },
      newer: function (v, ref) { return 'В ветке ' + ref + ' код новее этой страницы: страница собрана по версии ' + v + '.'; },
      unchecked: function (ref) { return 'Код — из ветки ' + ref + '.'; },
      showPinned: function (v) { return 'Показать версию ' + v; },
      showCurrent: 'Показать текущий код',
      pinned: function (v) { return 'Показана версия ' + v + ' — по ней собрана эта страница.'; },
      showAudited: function (v) { return 'Показать проверенную аудитом версию ' + v; },
      auditShown: function (v) { return 'Показана версия ' + v + ' — по ней шёл аудит описания.'; },
      fold: 'Только формулировки', copy: 'Копировать', copied: 'Скопировано', expand: 'Развернуть', collapse: 'Свернуть',
      proof: function (n) { return '… доказательство: ' + n + ' ' + plural(n, ['строка', 'строки', 'строк']); },
      treeDeps: function (n) { return 'Все зависимости — ' + n + ' ' + plural(n, ['файл', 'файла', 'файлов']) + ' (дерево)'; },
      treeUsers: function (n) { return 'Всё, что опирается на файл, прямо и через другие, — ' + n + ' ' + plural(n, ['файл', 'файла', 'файлов']); },
      dup: 'уже показан выше',
      search: 'Файл, теорема или определение, слово из описания', allDirs: 'Все папки', allTags: 'Все направления', allStates: 'Любой аудит',
      namesWait: 'имена теорем загружаются…', inNames: 'объявления',
      states: ['аудита ещё не было', 'аудит проведён', 'аудит по прежней версии файла'],
      cols: ['Файл', 'О чём', 'Qed', 'Аудит'],
      date: function (iso) { var p = String(iso).split('-'); return p[2] + '.' + p[1] + '.' + p[0]; },
      found: function (n, total) { return 'Найдено: ' + n + ' из ' + total; },
      showAll: function (n) { return 'Показать все (' + n + ')'; },
      fromCode: 'строка заголовка файла',
      none: 'Ничего не найдено.',
    },
    en: {
      loading: 'Loading the code from the repository…',
      failed: 'The code did not load.',
      failedLong: 'GitHub did not respond. The file can be opened directly:',
      same: function (v) { return 'The code matches version ' + v + ', the one this page was built from.'; },
      newer: function (v, ref) { return 'The code on ' + ref + ' is newer than this page: the page was built from version ' + v + '.'; },
      unchecked: function (ref) { return 'Code from the ' + ref + ' branch.'; },
      showPinned: function (v) { return 'Show version ' + v; },
      showCurrent: 'Show the current code',
      pinned: function (v) { return 'Showing version ' + v + ', the one this page was built from.'; },
      showAudited: function (v) { return 'Show the audited version ' + v; },
      auditShown: function (v) { return 'Showing version ' + v + ', the one the description was audited against.'; },
      fold: 'Statements only', copy: 'Copy', copied: 'Copied', expand: 'Expand', collapse: 'Collapse',
      proof: function (n) { return '… proof: ' + n + ' line' + (n === 1 ? '' : 's'); },
      treeDeps: function (n) { return 'All dependencies — ' + n + ' file' + (n === 1 ? '' : 's') + ' (tree)'; },
      treeUsers: function (n) { return 'Everything that relies on this file, directly or through others — ' + n + ' file' + (n === 1 ? '' : 's'); },
      dup: 'shown above',
      search: 'File, theorem or definition, a word from the description', allDirs: 'All folders', allTags: 'All directions', allStates: 'Any audit state',
      namesWait: 'loading theorem names…', inNames: 'declarations',
      states: ['not audited yet', 'audited', 'audited at an earlier version of the file'],
      cols: ['File', 'About', 'Qed', 'Audit'],
      date: function (iso) { var p = String(iso).split('-'), m = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec']; return Number(p[2]) + ' ' + m[Number(p[1]) - 1] + ' ' + p[0]; },
      found: function (n, total) { return 'Found: ' + n + ' of ' + total; },
      showAll: function (n) { return 'Show all (' + n + ')'; },
      fromCode: 'header line of the file',
      none: 'Nothing found.',
    },
  };

  function plural(n, forms) {
    var a = Math.abs(n) % 100, b = a % 10;
    if (a > 10 && a < 20) return forms[2];
    if (b > 1 && b < 5) return forms[1];
    if (b === 1) return forms[0];
    return forms[2];
  }
  function lang() { return /^en/i.test(document.documentElement.lang || '') || location.pathname.indexOf('/en/') === 0 ? 'en' : 'ru'; }
  function t() { return T[lang()]; }
  function base() { return location.pathname.indexOf('/en/') === 0 ? '/en/' : '/'; }
  function cardHref(p) { return base() + (DB + p).toLowerCase(); }
  function esc(s) { return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;'); }
  function link(p, text) { return '<a class="internal" href="' + esc(cardHref(p)) + '">' + esc(text || p.split('/').pop()) + '</a>'; }

  // ── реестр ──────────────────────────────────────────────────────────────────
  // files[i] = [path, qed, state, version, tags, deps, headline, summaryRu, summaryEn, auditDate, auditModels];
  // state: 0 — аудита не было, 1 — аудит проведён, 2 — проведён по прежней версии файла
  // Страницы не несут номера реестра (иначе каждая пересборка меняла бы все карточки): реестр запрашивается
  // с проверкой свежести у сервера (cache: no-cache — ответ 304, пока файл тот же) и держится до перезагрузки.
  var regPromise = null;
  function registry() {
    if (!regPromise) {
      regPromise = fetch(REG_URL, { cache: 'no-cache' }).then(function (r) {
        if (!r.ok) throw new Error('registry ' + r.status);
        return r.json();
      }).then(function (reg) {
        reg.index = new Map(reg.files.map(function (f, i) { return [f[0], i]; }));
        reg.rdeps = reg.files.map(function () { return []; });
        reg.files.forEach(function (f, i) { (f[5] || []).forEach(function (d) { reg.rdeps[d].push(i); }); });
        return reg;
      });
      regPromise.catch(function () { regPromise = null; });
    }
    return regPromise;
  }

  // ── подсветка Rocq ──────────────────────────────────────────────────────────
  function words(s) { var m = new Set(); s.split(/\s+/).forEach(function (w) { if (w) m.add(w); }); return m; }
  var DECL = words('Theorem Lemma Corollary Proposition Fact Remark Example Property Definition Fixpoint CoFixpoint Function Inductive CoInductive Variant Record Structure Class Instance Axiom Axioms Parameter Parameters Conjecture Ltac Let');
  var VERN = words('Variable Variables Hypothesis Hypotheses Context Section Module End Require Import Export From Open Close Scope Local Global Notation Infix Reserved Tactic Hint Hints Resolve Rewrite Unfold Constructors Arguments Implicit Set Unset Check Print Assumptions Eval Compute Search About Locate Proof Program Coercion Canonical Opaque Transparent Declare Create HintDb Generalizable Include Obligation Next Solve Obligations Goal Show Strategy Universe Universes Polymorphic Monomorphic Delimit Bind Typeclasses Instances Existing Default Proof Defined Qed Admitted Abort Mutual Scheme Combined Induction Inversion Derive');
  var GALL = words('forall exists exists2 fun match with end let in if then else return as fix cofix struct Prop Type SProp where for is');
  var TAC = words('intros intro apply eapply exact eexact rewrite erewrite setoid_rewrite simpl unfold fold destruct edestruct induction split left right reflexivity symmetry transitivity assumption eassumption lia lra nia nra psatz ring field ring_simplify field_simplify auto eauto tauto intuition firstorder exists eexists assert enough pose set specialize generalize inversion subst congruence discriminate injection contradiction exfalso constructor econstructor vm_compute native_compute compute cbv cbn hnf red replace f_equal case elim now try repeat first solve trivial easy change clear revert rename remember refine decide omega exact_no_check by using do progress idtac fail cut absurd contradict dependent pattern instantiate unshelve shelve all lazy timeout abstract after before at');

  function tokenize(src) {
    var toks = [], i = 0, n = src.length, expectName = false, line = 1;
    var proofs = [], openProof = 0, decls = {};
    function push(cls, s) { toks.push([cls, s]); for (var k = 0; k < s.length; k++) if (s.charCodeAt(k) === 10) line++; }
    while (i < n) {
      var c = src[i], j;
      if (c === '(' && src[i + 1] === '*') {
        var depth = 1, doc = src[i + 2] === '*' && src[i + 3] !== ')';
        j = i + 2;
        while (j < n && depth > 0) {
          if (src[j] === '(' && src[j + 1] === '*') { depth++; j += 2; }
          else if (src[j] === '*' && src[j + 1] === ')') { depth--; j += 2; }
          else if (src[j] === '"') { j++; while (j < n) { if (src[j] === '"') { if (src[j + 1] === '"') { j += 2; continue; } j++; break; } j++; } }
          else j++;
        }
        push(doc ? 'cd' : 'c', src.slice(i, j)); i = j; continue;
      }
      if (c === '"') {
        j = i + 1;
        while (j < n) { if (src[j] === '"') { if (src[j + 1] === '"') { j += 2; continue; } j++; break; } j++; }
        push('s', src.slice(i, j)); i = j; expectName = false; continue;
      }
      if (/[A-Za-z_]/.test(c)) {
        j = i + 1;
        while (j < n && /[\w']/.test(src[j])) j++;
        while (src[j] === '.' && /[A-Za-z_]/.test(src[j + 1] || '')) { j++; while (j < n && /[\w']/.test(src[j])) j++; }
        var w = src.slice(i, j), cls = '';
        if (expectName) { cls = 'df'; expectName = false; if (!(w in decls)) decls[w] = line; }
        else if (DECL.has(w)) { cls = 'k'; expectName = true; }
        else if (w === 'Qed' || w === 'Defined') { cls = 'q'; if (openProof) { proofs.push([openProof, line]); openProof = 0; } }
        else if (w === 'Admitted' || w === 'Abort') { cls = 'a'; if (openProof) { proofs.push([openProof, line]); openProof = 0; } }
        else if (w === 'Proof') { cls = 'k'; openProof = line; }
        else if (VERN.has(w)) cls = 'k';
        else if (GALL.has(w)) cls = 'g';
        else if (TAC.has(w)) cls = 't';
        push(cls, w); i = j; continue;
      }
      if (/[0-9]/.test(c)) {
        j = i + 1;
        while (j < n && /[0-9]/.test(src[j])) j++;
        push('n', src.slice(i, j)); i = j; continue;
      }
      j = i + 1;
      while (j < n && !/[A-Za-z_0-9"(]/.test(src[j])) j++;
      var run = src.slice(i, j);
      if (/\S/.test(run)) expectName = false;
      push('', run); i = j;
    }
    return { toks: toks, proofs: proofs, decls: decls };
  }

  function renderLines(src) {
    src = src.replace(/\r\n?/g, '\n');
    if (src.endsWith('\n')) src = src.slice(0, -1);
    var tk = tokenize(src), lines = [''], k, p;
    tk.toks.forEach(function (tok) {
      var parts = tok[1].split('\n');
      for (p = 0; p < parts.length; p++) {
        if (p > 0) lines.push('');
        if (parts[p]) lines[lines.length - 1] += tok[0] ? '<span class="' + tok[0] + '">' + esc(parts[p]) + '</span>' : esc(parts[p]);
      }
    });
    var inProof = new Uint8Array(lines.length + 2), marks = {};
    tk.proofs.forEach(function (pr) {
      if (pr[1] - pr[0] < 2) return;
      for (k = pr[0] + 1; k < pr[1]; k++) inProof[k] = 1;
      marks[pr[0]] = pr[1] - pr[0] - 1;
    });
    var out = [], L = t();
    for (k = 1; k <= lines.length; k++) {
      out.push('<div class="mc-row' + (inProof[k] ? ' mc-pf' : '') + '" id="L' + k + '"><span class="mc-n">' + k + '</span><span class="mc-t">' + (lines[k - 1] || ' ') + '</span></div>');
      if (marks[k]) out.push('<div class="mc-row mc-pm"><span class="mc-n"></span><span class="mc-t">  ' + esc(L.proof(marks[k])) + '</span></div>');
    }
    return out.join('');
  }

  // ── git blob: sha1("blob <len>\0" + bytes) ───────────────────────────────────
  function blobSha(buf) {
    if (!window.crypto || !crypto.subtle) return Promise.resolve(null);
    var head = new TextEncoder().encode('blob ' + buf.byteLength + '\0');
    var all = new Uint8Array(head.length + buf.byteLength);
    all.set(head); all.set(new Uint8Array(buf), head.length);
    return crypto.subtle.digest('SHA-1', all).then(function (d) {
      return Array.prototype.map.call(new Uint8Array(d), function (b) { return ('0' + b.toString(16)).slice(-2); }).join('');
    }).catch(function () { return null; });
  }

  // Свёрнутый раздел «Код» под заголовком h (до следующего заголовка второго уровня) или null.
  function foldAfter(h) {
    for (var x = h && h.nextElementSibling; x && x.tagName !== 'H2'; x = x.nextElementSibling) {
      if (x.matches('details[data-mc-codefold]')) return x;
      var inner = x.querySelector && x.querySelector('details[data-mc-codefold]');
      if (inner) return inner;
    }
    return null;
  }
  function foldAfterId(id) {
    var h = id && document.getElementById(id);
    return h && h.tagName === 'H2' ? foldAfter(h) : null;
  }
  function focusLine(n, smooth) {
    var row = document.getElementById('L' + n);
    if (!row) return false;
    var fold = row.closest('details[data-mc-codefold]');
    if (fold && !fold.open) fold.open = true;
    var old = document.querySelectorAll('.mc-row.mc-hl');
    for (var i = 0; i < old.length; i++) old[i].classList.remove('mc-hl');
    row.classList.add('mc-hl');
    var box = row.closest('.mc-src');
    if (box && box.closest('.mc-fold') && row.classList.contains('mc-pf')) box.closest('.mc-code').classList.remove('mc-fold');
    row.scrollIntoView({ block: 'center', behavior: smooth ? 'smooth' : 'auto' });
    return true;
  }

  // ── просмотрщик кода ───────────────────────────────────────────────────────
  function initCode(el) {
    el.setAttribute('data-mc-ready', '');
    var d = el.dataset, L = t();
    var gh = 'https://github.com/' + d.repo + '/blob/' + d.ref + '/' + d.path;
    var raw = function (ref) { return 'https://raw.githubusercontent.com/' + d.repo + '/' + ref + '/' + d.path; };
    el.innerHTML = '<div class="mc-bar"><span class="mc-st" aria-live="polite">' + esc(L.loading) + '</span><span class="mc-sp"></span>'
      + '<button type="button" data-a="fold" aria-pressed="false">' + esc(L.fold) + '</button>'
      + '<button type="button" data-a="copy">' + esc(L.copy) + '</button>'
      + '<button type="button" data-a="open">' + esc(L.expand) + '</button>'
      + '<a class="external" href="' + esc(gh) + '" target="_blank" rel="noopener">GitHub</a></div>'
      + '<div class="mc-src" tabindex="0"><p class="mc-load">' + esc(L.loading) + '</p></div>';
    var st = el.querySelector('.mc-st'), box = el.querySelector('.mc-src'), text = '', pinned = false;

    function load(ref) {
      return fetch(raw(ref)).then(function (r) {
        if (!r.ok) throw new Error(String(r.status));
        return r.arrayBuffer();
      }).then(function (buf) { return { buf: buf, text: new TextDecoder('utf-8').decode(buf) }; });
    }
    function show(src) {
      text = src;
      box.innerHTML = renderLines(src);
      var m = /^#L(\d+)$/.exec(location.hash);
      if (m) focusLine(m[1]);
    }
    // карточка проверена по более ранней версии файла: кнопка показать именно её
    var auditBtn = function () { return d.auditCommit ? ' <button type="button" data-a="audit">' + esc(L.showAudited(d.auditVer)) + '</button>' : ''; };
    function current() {
      return load(d.ref).then(function (res) {
        show(res.text);
        pinned = false;
        return blobSha(res.buf).then(function (sha) {
          if (!sha || !d.blob) { st.textContent = L.unchecked(d.ref); st.classList.remove('mc-warn'); st.insertAdjacentHTML('beforeend', auditBtn()); return; }
          if (sha === d.blob) { st.textContent = L.same(d.ver); st.classList.remove('mc-warn'); st.insertAdjacentHTML('beforeend', auditBtn()); return; }
          st.classList.add('mc-warn');
          st.innerHTML = esc(L.newer(d.ver, d.ref)) + (d.commit ? ' <button type="button" data-a="pin">' + esc(L.showPinned(d.ver)) + '</button>' : '') + auditBtn();
        });
      });
    }
    var started = false;
    function start() {
      if (started) return;
      started = true;
      current().catch(function () {
        st.textContent = L.failed;
        st.classList.add('mc-warn');
        box.innerHTML = '<p class="mc-fail">' + esc(L.failedLong) + ' <a class="external" href="' + esc(gh) + '" target="_blank" rel="noopener">' + esc(d.path) + '</a></p>';
      });
    }
    // Раздел «Код» свёрнут (render.cjs codeBlock): код грузится, когда раздел открывают. Адрес со строкой файла (#L…)
    // или с якорем самого раздела открывает его сразу.
    var fold = el.closest('details[data-mc-codefold]');
    if (fold && !fold.open) {
      fold.addEventListener('toggle', function () { if (fold.open) start(); });
      if (/^#L\d+$/.test(location.hash) || (location.hash && foldAfterId(decodeURIComponent(location.hash.slice(1))) === fold)) fold.open = true;
    } else start();

    el.addEventListener('click', function (e) {
      var b = e.target.closest('button[data-a]');
      if (!b) return;
      var a = b.getAttribute('data-a');
      if (a === 'fold') {
        var on = !el.classList.contains('mc-fold');
        el.classList.toggle('mc-fold', on);
        b.setAttribute('aria-pressed', on ? 'true' : 'false');
      } else if (a === 'copy') {
        if (!text || !navigator.clipboard) return;
        navigator.clipboard.writeText(text).then(function () {
          b.textContent = L.copied;
          setTimeout(function () { b.textContent = L.copy; }, 1500);
        });
      } else if (a === 'open') {
        var open = box.classList.toggle('mc-open');
        b.textContent = open ? L.collapse : L.expand;
      } else if (a === 'pin') {
        load(d.commit).then(function (res) {
          show(res.text);
          pinned = true;
          st.innerHTML = esc(L.pinned(d.ver)) + ' <button type="button" data-a="cur">' + esc(L.showCurrent) + '</button>';
        });
      } else if (a === 'audit') {
        load(d.auditCommit).then(function (res) {
          show(res.text);
          pinned = true;
          st.classList.remove('mc-warn');
          st.innerHTML = esc(L.auditShown(d.auditVer)) + ' <button type="button" data-a="cur">' + esc(L.showCurrent) + '</button>';
        });
      } else if (a === 'cur') {
        current();
      }
    });
  }

  // ── ссылки на файлы, которые страница пишет текстом (обратные зависимости) ───────
  function initRefs(root) {
    var refs = root.querySelectorAll('span.mc-ref[data-p]');
    for (var i = 0; i < refs.length; i++) {
      var s = refs[i], a = document.createElement('a');
      a.className = 'internal';
      a.href = cardHref(s.getAttribute('data-p'));
      a.textContent = s.textContent;
      s.replaceWith(a);
    }
  }

  // ── дерево зависимостей ─────────────────────────────────────────────────────
  function initTree(el) {
    el.setAttribute('data-mc-ready', '');
    var L = t();
    registry().then(function (reg) {
      var me = reg.index.get(el.getAttribute('data-path'));
      if (me === undefined) return;
      var deps = function (i) { return reg.files[i][5] || []; };
      var name = function (i) { return reg.files[i][0]; };
      function closure(next) {
        var seen = new Set(), stack = next(me).slice();
        while (stack.length) { var x = stack.pop(); if (seen.has(x)) continue; seen.add(x); Array.prototype.push.apply(stack, next(x)); }
        seen.delete(me);
        return seen;
      }
      var fwd = closure(deps), back = closure(function (i) { return reg.rdeps[i]; });
      var html = '';
      if (fwd.size) {
        var shown = new Set([me]);
        var rec = function (i) {
          var ch = deps(i).slice().sort(function (a, b) { return name(a) < name(b) ? -1 : 1; });
          if (!ch.length) return '';
          return '<ul>' + ch.map(function (c) {
            var first = !shown.has(c);
            shown.add(c);
            return '<li>' + link(name(c)) + (first ? rec(c) : (deps(c).length ? '<span class="mc-dup" title="' + esc(L.dup) + '">↑</span>' : '')) + '</li>';
          }).join('') + '</ul>';
        };
        html += '<details class="mc-dt"><summary>' + esc(L.treeDeps(fwd.size)) + '</summary>' + rec(me) + '</details>';
      }
      if (back.size) {
        var groups = {};
        back.forEach(function (i) { var p = name(i), dir = p.slice(0, p.lastIndexOf('/')); (groups[dir] = groups[dir] || []).push(p); });
        html += '<details class="mc-dt"><summary>' + esc(L.treeUsers(back.size)) + '</summary>' + Object.keys(groups).sort().map(function (dir) {
          return '<div class="mc-grp">' + esc(dir) + ' (' + groups[dir].length + ')</div><ul>' + groups[dir].sort().map(function (p) { return '<li>' + link(p) + '</li>'; }).join('') + '</ul>';
        }).join('') + '</details>';
      }
      el.innerHTML = html;
    }).catch(function () { /* без реестра — только прямые связи, они уже на странице */ });
  }

  // ── поиск по базе (главная раздела) ─────────────────────────────────────────
  function initIndex(el) {
    el.setAttribute('data-mc-ready', '');
    var L = t(), en = lang() === 'en';
    registry().then(function (reg) {
      var dirs = Array.from(new Set(reg.files.map(function (f) { return f[0].slice(0, f[0].lastIndexOf('/')); }))).sort();
      // направления — в порядке дерева (реестр пишет их обходом: родитель, затем его дети), с отступом по глубине
      var tags = Object.keys(reg.tags || {});
      var depth = function (x) { var d = 0; for (var y = reg.tags[x].parent; y && reg.tags[y]; y = reg.tags[y].parent) d++; return d; };
      var tagLabel = function (x) { var n = reg.tags[x]; return new Array(depth(x) + 1).join('   ') + ((en ? n.en : n.ru) || x); };
      el.innerHTML = '<div class="mc-ctl"><input type="search" placeholder="' + esc(L.search) + '" aria-label="' + esc(L.search) + '">'
        + '<select data-f="dir"><option value="">' + esc(L.allDirs) + '</option>' + dirs.map(function (x) { return '<option>' + esc(x) + '</option>'; }).join('') + '</select>'
        + (tags.length ? '<select data-f="tag"><option value="">' + esc(L.allTags) + '</option>' + tags.map(function (x) { return '<option value="' + esc(x) + '">' + esc(tagLabel(x)) + '</option>'; }).join('') + '</select>' : '')
        + '<select data-f="state"><option value="">' + esc(L.allStates) + '</option>' + L.states.map(function (s, i) { return '<option value="' + i + '">' + esc(s) + '</option>'; }).join('') + '</select></div>'
        + '<p class="mc-count"></p><div class="mc-out"></div>';
      var q = el.querySelector('input'), out = el.querySelector('.mc-out'), count = el.querySelector('.mc-count'), limit = 100, timer = 0;
      // метки файла вместе со всеми их предками: выбор направления находит и файлы его под-направлений
      var tagSet = function (f) { var s = new Set(); (f[4] || []).forEach(function (x) { for (var y = x; y && !s.has(y); y = reg.tags[y] && reg.tags[y].parent) s.add(y); }); return s; };
      // датчик аудита: зелёный — аудит был, красный — не было; в подсказке — дата и модели
      var dot = function (f) {
        var ok = f[2] > 0, tip = L.states[f[2]] + (ok && f[9] ? ' · ' + L.date(f[9]) + (f[10] ? ' · ' + f[10] : '') : '');
        return '<span class="mc-dot mc-dot-' + (ok ? 'ok' : 'no') + '" role="img" title="' + esc(tip) + '" aria-label="' + esc(tip) + '"></span>';
      };
      function about(f) { var s = en ? (f[8] || f[7]) : f[7]; return s ? esc(s) : (f[6] ? '<span class="mc-hint" title="' + esc(L.fromCode) + '">' + esc(f[6]) + '</span>' : ''); }
      // имена объявлений (names.json, порядок как в реестре) — подгружаются, когда начинают искать
      var names = null, namesReq = null;
      function ensureNames() {
        if (namesReq) return;
        namesReq = fetch(NAMES_URL, { cache: 'no-cache' }).then(function (r) { if (!r.ok) throw new Error(String(r.status)); return r.json(); })
          .then(function (a) { if (a && a.length === reg.files.length) { names = a.map(function (s) { return s.split(' '); }); draw(); } })
          .catch(function () { namesReq = null; });
      }
      function draw() {
        var words = q.value.toLowerCase().split(/\s+/).filter(Boolean);
        var dir = el.querySelector('[data-f="dir"]').value;
        var tagSel = el.querySelector('[data-f="tag"]'), tag = tagSel ? tagSel.value : '';
        var state = el.querySelector('[data-f="state"]').value;
        var hits = {};
        var rows = [];
        reg.files.forEach(function (f, i) {
          if (dir && f[0].slice(0, f[0].lastIndexOf('/')) !== dir) return;
          if (state !== '' && String(f[2]) !== state) return;
          if (tag && !tagSet(f).has(tag)) return;
          if (!words.length) { rows.push(i); return; }
          var hay = (f[0] + ' ' + (f[6] || '') + ' ' + (f[7] || '') + ' ' + (f[8] || '') + ' ' + (f[4] || []).join(' ')).toLowerCase();
          var own = names ? names[i] : [];
          var found = [];
          var ok = words.every(function (w) {
            if (hay.indexOf(w) >= 0) return true;
            var hit = false;
            for (var k = 0; k < own.length; k++) if (own[k].toLowerCase().indexOf(w) >= 0) { hit = true; if (found.indexOf(own[k]) < 0 && found.length < 4) found.push(own[k]); }
            return hit;
          });
          if (!ok) return;
          rows.push(i);
          if (found.length) hits[i] = found;
        });
        count.textContent = L.found(rows.length, reg.files.length) + (words.length && !names ? ' · ' + L.namesWait : '');
        if (!rows.length) { out.innerHTML = '<p class="mc-hint">' + esc(L.none) + '</p>'; return; }
        var shown = rows.slice(0, limit);
        out.innerHTML = '<div class="mc-scroll"><table class="mc-tbl"><thead><tr>' + L.cols.map(function (c, i) { return '<th' + (i === 2 ? ' class="mc-num"' : i === 3 ? ' class="mc-c"' : '') + '>' + esc(c) + '</th>'; }).join('') + '</tr></thead><tbody>'
          + shown.map(function (i) {
            var f = reg.files[i], dirp = f[0].slice(0, f[0].lastIndexOf('/'));
            var nm = hits[i] ? '<span class="mc-names">' + esc(L.inNames) + ': ' + hits[i].map(function (n) { return '<code>' + esc(n) + '</code>'; }).join(' ') + '</span>' : '';
            return '<tr><td>' + link(f[0]) + '<span class="mc-dir">' + esc(dirp) + '</span></td><td>' + about(f) + nm + '</td><td class="mc-num">' + f[1] + '</td><td class="mc-c">' + dot(f) + '</td></tr>';
          }).join('') + '</tbody></table></div>'
          + (rows.length > limit ? '<button type="button" class="mc-all">' + esc(L.showAll(rows.length)) + '</button>' : '');
      }
      el.addEventListener('input', function () { if (q.value.trim()) ensureNames(); clearTimeout(timer); limit = 100; timer = setTimeout(draw, 120); });
      el.addEventListener('change', function () { limit = 100; draw(); });
      el.addEventListener('click', function (e) { if (e.target.closest('button.mc-all')) { limit = Infinity; draw(); } });
      draw();
    }).catch(function () { el.removeAttribute('data-mc-ready'); });
  }

  // Ссылки «строка N» и имена объявлений: прокрутить к строке в просмотрщике вместо перехода на GitHub. Код ещё не
  // загружен (раздел «Код» свёрнут) — раздел открывается, а к строке ведёт сама загрузка: она смотрит на адрес #L….
  document.addEventListener('click', function (e) {
    var a = e.target.closest && e.target.closest('a.mc-line[data-ln]');
    if (!a || e.ctrlKey || e.metaKey || e.shiftKey || e.button) return;
    var n = a.getAttribute('data-ln');
    var fold = null, all = document.querySelectorAll('details[data-mc-codefold]');
    for (var i = 0; i < all.length && !fold; i++) if (!all[i].closest('.popover')) fold = all[i];
    if (!document.getElementById('L' + n) && !fold) return;
    e.preventDefault();
    e.stopPropagation();
    history.replaceState(history.state, '', '#L' + n);
    if (!focusLine(n, true) && fold) fold.open = true;
  }, true);

  // ── строка навигации по разделам страницы (tools/math/toc.cjs) ─────────────
  // Строка прилипает под шапкой сайта (на проде шапка #lib-hdr закреплена сверху, в DEV шапки нет — к краю окна)
  // и подсвечивает раздел, который сейчас на экране: раздел становится текущим, когда его заголовок поднимается
  // в верхнюю треть видимой части; в начале страницы — первый раздел, у конца страницы — последний видимый.
  // Щелчок по разделу: плавно к заголовку; выбранный раздел подсвечен, пока читатель сам не прокрутит страницу.
  var tocs = [];
  var tocTick = false;
  // Низ верхнего меню над колонкой строки: шапка прода #lib-hdr, а в узком окне — и левая панель Quartz, которая
  // становится липкой полосой сверху. Берутся закреплённые элементы у верхнего края (или сразу под уже найденным),
  // невысокие (меньше половины окна) и лежащие над колонкой строки; высокая колонка-проводник слева не в счёт.
  var TOP_BARS = '#lib-hdr, body > header, #quartz-body > .sidebar';
  function headerBottom(el) {
    var col = el.getBoundingClientRect();
    var bars = [];
    var list = document.querySelectorAll(TOP_BARS);
    for (var i = 0; i < list.length; i++) {
      var cs = getComputedStyle(list[i]);
      if ((cs.position !== 'fixed' && cs.position !== 'sticky') || cs.display === 'none' || cs.visibility === 'hidden') continue;
      var r = list[i].getBoundingClientRect();
      if (r.height > 0 && r.height < window.innerHeight / 2 && r.left < col.right && r.right > col.left) bars.push(r);
    }
    bars.sort(function (a, b) { return a.top - b.top; });
    var b = 0;
    for (var j = 0; j < bars.length; j++) if (bars[j].top <= b + 1 && bars[j].bottom > b) b = bars[j].bottom;
    return Math.max(0, Math.round(b));
  }
  function tocOffset(t) { return headerBottom(t.el) + t.el.offsetHeight + 8; }
  function tocScroll(t, h, smooth) {
    var y = h.getBoundingClientRect().top + window.pageYOffset - tocOffset(t);
    var still = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
    window.scrollTo({ top: Math.max(0, Math.round(y)), behavior: smooth && !still ? 'smooth' : 'auto' });
  }
  function tocEdges(t) {
    var b = t.inner;
    t.el.classList.toggle('mc-toc-l', b.scrollLeft > 2);
    t.el.classList.toggle('mc-toc-r', b.scrollLeft + b.clientWidth < b.scrollWidth - 2);
  }
  function tocReveal(t, a) {
    var br = t.inner.getBoundingClientRect(), ar = a.getBoundingClientRect(), pad = 28;
    var dx = ar.left < br.left + pad ? ar.left - br.left - pad : (ar.right > br.right - pad ? ar.right - br.right + pad : 0);
    if (dx) t.inner.scrollBy({ left: dx, behavior: 'smooth' });
  }
  function tocSet(t, it) {
    if (t.active === it) return;
    if (t.active) { t.active.a.classList.remove('mc-toc-on'); t.active.a.removeAttribute('aria-current'); }
    t.active = it;
    if (!it) return;
    it.a.classList.add('mc-toc-on');
    it.a.setAttribute('aria-current', 'location');
    tocReveal(t, it.a);
  }
  function tocUpdate() {
    tocTick = false;
    tocs = tocs.filter(function (t) { return document.body.contains(t.el); });
    var pad = '';
    var doc = document.documentElement;
    var atEnd = window.pageYOffset + window.innerHeight >= doc.scrollHeight - 2;
    for (var k = 0; k < tocs.length; k++) {
      var t = tocs[k];
      var top = headerBottom(t.el);
      t.el.style.top = top + 'px';
      var navH = t.el.offsetHeight;
      t.el.classList.toggle('mc-toc-stuck', window.pageYOffset > 0 && t.el.getBoundingClientRect().top <= top + 0.5);
      pad = (top + navH + 8) + 'px';
      tocEdges(t);
      if (t.pin) { tocSet(t, t.pin); continue; }
      var line = top + navH + Math.max(48, (window.innerHeight - top - navH) * 0.3);
      var cur = 0;
      for (var i = 0; i < t.items.length; i++) { if (t.items[i].h.getBoundingClientRect().top <= line) cur = i; else break; }
      if (atEnd) for (var j = t.items.length - 1; j > cur; j--) if (t.items[j].h.getBoundingClientRect().top < window.innerHeight - 24) { cur = j; break; }
      tocSet(t, t.items[cur]);
    }
    doc.style.scrollPaddingTop = pad; // переходы по якорям и прокрутка к строкам кода — ниже строки, а не под ней
  }
  function tocSchedule() { if (!tocTick) { tocTick = true; window.requestAnimationFrame(tocUpdate); } }
  window.addEventListener('scroll', function () {
    for (var k = 0; k < tocs.length; k++) {
      var t = tocs[k];
      if (t.settle) { clearTimeout(t.settle); t.settle = setTimeout(tocSettled(t), 180); } else if (t.pin) t.pin = null;
    }
    if (tocs.length) tocSchedule();
  }, { passive: true });
  window.addEventListener('resize', function () { if (tocs.length) tocSchedule(); });
  function tocSettled(t) { return function () { t.settle = 0; }; }
  function initToc(el) {
    el.setAttribute('data-mc-ready', '');
    var items = [];
    var links = el.querySelectorAll('a[href^="#"]');
    for (var i = 0; i < links.length; i++) {
      var h = document.getElementById(decodeURIComponent(links[i].getAttribute('href').slice(1)));
      if (h) items.push({ a: links[i], h: h });
    }
    if (!items.length) return;
    var t = { el: el, inner: el.querySelector('.mc-toc-in') || el, items: items, active: null, pin: null, settle: 0 };
    tocs.push(t);
    t.inner.addEventListener('scroll', function () { tocEdges(t); }, { passive: true });
    tocUpdate();
    // открыли адрес с якорем раздела: заголовок — под строкой, а не под ней спрятан
    var hit = location.hash && document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (hit && (el.compareDocumentPosition(hit) & 4) && hit.getBoundingClientRect().top < tocOffset(t) - 4) tocScroll(t, hit, false);
  }
  document.addEventListener('click', function (e) {
    var a = e.target.closest && e.target.closest('.mc-toc a[href^="#"]');
    if (!a || e.ctrlKey || e.metaKey || e.shiftKey || e.button) return;
    for (var k = 0; k < tocs.length; k++) {
      for (var i = 0; i < tocs[k].items.length; i++) {
        var t = tocs[k], it = t.items[i];
        if (it.a !== a) continue;
        e.preventDefault();
        e.stopPropagation();
        t.pin = it;
        clearTimeout(t.settle);
        t.settle = setTimeout(tocSettled(t), 300);
        tocSet(t, it);
        var fold = foldAfter(it.h); // пункт «Код» открывает свёрнутый раздел
        if (fold && !fold.open) fold.open = true;
        tocScroll(t, it.h, true);
        history.replaceState(history.state, '', '#' + it.h.id);
        return;
      }
    }
  }, true);

  // ── дерево раздела в DEV (решения автора 31-А, 37-А) ──────────────────────────────────────────────────────────────
  // Левое меню раздела по его файлу menu.json (формат — site/math/MENU.md) на страницах разделов из списка /menus.json
  // (section-menus/1, пишет branch.cjs build): /math/ (меню пишет topics.cjs), /logic/ (branch.cjs), база /db/
  // (math-cards.cjs) — и их английские /en/…; в левой колонке Quartz, под деревом файлов («Проводником»). На проде меню раздела рисует слой темы (nav.js Алега);
  // где он есть (#lib-hdr, #lib-corpus, window.HSMenu, /theme/nav.js), дерево не рисуется — меню на странице одно. Адреса: русские —
  // url_dev (страница копии DEV, кириллица), без него — url; английские — url_en (нет его — русская страница). Раскрыты
  // ветка текущей страницы и ветки, раскрытые читателем; переход SPA уносит дерево вместе со старой страницей —
  // на событие «nav» оно рисуется заново.
  var MENUS_URL = '/menus.json';
  // списка нет (сборка до 09.12.2026) — меню только у «Математики»
  var MENUS_DEFAULT = [{ section: 'math', ru: 'Математика', en: 'Mathematics', prefix: '/math', prefix_en: '/en/math', menu: '/math/menu.json' }];
  var MOBILE = '(max-width: 800px)'; // граница мобильной вёрстки Quartz
  // list — разделы с меню; data, req — меню по адресу файла; open — ветки, раскрытые читателем (ключ — раздел:пункт)
  var sm = { list: null, listReq: null, data: {}, req: {}, open: {} };
  // слой темы: его узлы и данные — или уже его скрипт в head (он стоит с defer и выполняется после этого файла)
  function smTheme() {
    return !!(window.HSMenu || document.getElementById('lib-hdr') || document.getElementById('lib-corpus')
      || document.querySelector('script[src*="/theme/nav.js"]'));
  }
  function smDec(s) { try { return decodeURIComponent(s); } catch (e) { return s; } }
  function smPath(p) { p = smDec(String(p)).replace(/\.html$/, '').replace(/\/index$/, '').replace(/\/+$/, ''); return p || '/'; }
  function smDrop() { var old = document.querySelectorAll('nav[data-mc-sm]'); for (var i = 0; i < old.length; i++) old[i].remove(); }
  function smJson(url) { return fetch(url, { cache: 'no-cache' }).then(function (r) { if (!r.ok) throw new Error(String(r.status)); return r.json(); }); }
  // раздел страницы: адрес начинается с его prefix (русская страница) или prefix_en (английская)
  function smSection(here) {
    var en = here.indexOf('/en/') === 0;
    for (var i = 0; i < sm.list.length; i++) {
      var p = en ? sm.list[i].prefix_en : sm.list[i].prefix;
      if (p && (here === p || here.indexOf(p + '/') === 0)) return sm.list[i];
    }
    return null;
  }
  function initMenu() {
    if (smTheme()) { smDrop(); return; }
    if (!sm.list) {
      if (!sm.listReq) {
        sm.listReq = smJson(MENUS_URL).then(function (d) { sm.list = d && d.sections && d.sections.length ? d.sections : MENUS_DEFAULT; },
          function () { sm.list = MENUS_DEFAULT; }).then(initMenu);
      }
      return;
    }
    var en = location.pathname.indexOf('/en/') === 0;
    var here = smPath(location.pathname), hash = smDec(location.hash.slice(1));
    var sec = smSection(here);
    if (!sec || !sec.menu) { smDrop(); return; }
    var side = document.querySelector('.left.sidebar');
    if (!side) return;
    var data = sm.data[sec.menu];
    if (!data) {
      if (!sm.req[sec.menu]) {
        sm.req[sec.menu] = smJson(sec.menu).then(function (d) { sm.data[sec.menu] = d; initMenu(); }, function () { sm.req[sec.menu] = null; });
      }
      return;
    }
    var pre = (sec.section || sec.prefix) + ':';
    var label = function (e) { return en ? (e.en || e.ru) : e.ru; };
    var href = function (e) { return en ? e.url_en : (e.url_dev || e.url); };
    var walkMenu = function (list, fn) { for (var i = 0; i < list.length; i++) { fn(list[i]); if (list[i].items) walkMenu(list[i].items, fn); } };
    // текущий пункт — по адресу страницы; у нескольких пунктов один адрес (хаб и его разделы) — пункт с якорем адреса,
    // без якоря в адресе — пункт без якоря; страницы нет в меню (карточка базы) — ближайший пункт по началу адреса
    var hits = [];
    walkMenu(data.groups, function (e) {
      var u = href(e);
      if (!u) return;
      var k = u.indexOf('#');
      if (smPath(k < 0 ? u : u.slice(0, k)) === here) hits.push({ e: e, h: k < 0 ? '' : smDec(u.slice(k + 1)) });
    });
    var exact = hits.filter(function (x) { return hash && x.h === hash; });
    var cur = (exact.length ? exact : hits.filter(function (x) { return !x.h; })).map(function (x) { return x.e; });
    var kind = 'page';
    if (!cur.length) {
      var best = null, len = 0;
      walkMenu(data.groups, function (e) {
        var u = href(e);
        if (!u || u.indexOf('#') >= 0) return;
        var p = smPath(u);
        if (here.indexOf(p + '/') === 0 && p.length > len) { best = e; len = p.length; }
      });
      if (best) { cur = [best]; kind = 'true'; }
    }
    var holds = function (e) { return cur.indexOf(e) >= 0 || (e.items || []).some(holds); };
    var item = function (e, key) {
      var u = href(e), ru = en && !u && (e.url_dev || e.url);
      var a = u || ru
        ? '<a href="' + esc(u || ru) + '"' + (ru ? ' hreflang="ru" data-router-ignore' : '')
          + (cur.indexOf(e) >= 0 ? ' aria-current="' + kind + '"' : '') + '>' + esc(label(e)) + '</a>'
        : '<span>' + esc(label(e)) + '</span>';
      if (!e.items) return '<li>' + a + '</li>';
      return '<li><details data-k="' + esc(pre + key) + '"' + (holds(e) || sm.open[pre + key] === true ? ' open' : '') + '><summary>' + a + '</summary><ul>'
        + e.items.map(function (x, i) { return item(x, key + '.' + i); }).join('') + '</ul></details></li>';
    };
    var box = sm.open[pre + 'box'] !== undefined ? sm.open[pre + 'box'] : !window.matchMedia(MOBILE).matches; // на телефоне — свёрнуто
    var title = data.title || {};
    var nav = side.querySelector(':scope > nav[data-mc-sm]');
    if (!nav) {
      smDrop();
      nav = document.createElement('nav');
      nav.className = 'mc-sm';
      nav.setAttribute('data-mc-sm', '');
      // общее меню по сайту — вверху, меню раздела — под ним (слово автора 08.12, подтверждено 09.12.2026):
      // в DEV общее меню — «Проводник», поэтому дерево раздела встаёт сразу за ним; нет «Проводника» — в конец колонки
      var ex = side.querySelector(':scope > .explorer');
      side.insertBefore(nav, ex ? ex.nextSibling : null);
    }
    nav.setAttribute('aria-label', en ? 'Section menu' : 'Меню раздела');
    nav.innerHTML = '<details data-k="' + esc(pre + 'box') + '"' + (box ? ' open' : '') + '><summary class="mc-sm-title">'
      + esc(en ? (title.en || sec.en || title.ru || '') : (title.ru || sec.ru || '')) + '</summary><ul>'
      + data.groups.map(function (g, i) { return item(g, String(i)); }).join('') + '</ul></details>';
    var on = nav.querySelector('[aria-current]'); // текущий пункт — в видимой части дерева (nav — position: relative)
    if (on && nav.scrollHeight > nav.clientHeight + 1) {
      var y = on.offsetTop;
      if (y < nav.scrollTop || y + on.offsetHeight > nav.scrollTop + nav.clientHeight) nav.scrollTop = Math.max(0, y - nav.clientHeight / 3);
    }
  }
  // ветки, раскрытые или свёрнутые читателем, помнятся до перезагрузки: клик по строке ветки, а не по ссылке в ней
  document.addEventListener('click', function (e) {
    var s = e.target.closest && e.target.closest('nav[data-mc-sm] summary');
    if (!s || e.target.closest('a')) return;
    var d = s.parentNode, k = d.getAttribute('data-k');
    if (k) sm.open[k] = !d.open;
  });
  window.addEventListener('hashchange', initMenu);

  function each(sel, fn) {
    var list = document.querySelectorAll(sel);
    for (var i = 0; i < list.length; i++) if (!list[i].closest('.popover')) fn(list[i]); // всплывающие превью Quartz не оживляем
  }
  function init() {
    each('[data-mc-code]:not([data-mc-ready])', initCode);
    each('[data-mc-tree]:not([data-mc-ready])', initTree);
    each('[data-mc-index]:not([data-mc-ready])', initIndex);
    each('[data-mc-toc]:not([data-mc-ready])', initToc);
    initRefs(document);
    tocUpdate(); // страница без строки навигации снимает её отступ прокрутки
    initMenu();
  }

  window.MathCards = { init: init, tokenize: tokenize, renderLines: renderLines };
  document.addEventListener('nav', init);
  init();
})();
