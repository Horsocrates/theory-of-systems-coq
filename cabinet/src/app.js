(function () {
  'use strict';

  const TABS = ['today', 'directions', 'questions', 'packages', 'decisions', 'repo', 'lines'];
  const HASH_TO_TAB = {
    today: 'today', 'сегодня': 'today',
    directions: 'directions', 'направления': 'directions',
    questions: 'questions', 'вопросы': 'questions',
    packages: 'packages', 'сдачи': 'packages',
    decisions: 'decisions', 'решения': 'decisions',
    repo: 'repo', 'папка': 'repo',
    lines: 'lines', 'линии': 'lines'
  };

  const KIND_LABELS = {
    'код': 'Код формализации',
    'том': 'Том «Математика»',
    'база': 'Аналитическая база',
    'перевод': 'Английские страницы и LaTeX',
    'инструмент': 'Инструменты'
  };

  const PACKAGE_COLUMNS = [
    { key: 'готовится', title: 'Готовится' },
    { key: 'сдано', title: 'Сдано' },
    { key: 'на приёмке', title: 'На приёмке' },
    { key: 'ждёт автора', title: 'Ждёт автора' },
    { key: 'принято', title: 'Принято' },
    { key: 'в main', title: 'В main' }
  ];

  const STORAGE_KEY = 'tos_author_cabinet_state_v1';
  const RU_LETTERS = ['а', 'б', 'в', 'г', 'д', 'е', 'ж', 'з', 'и', 'к'];
  const MONTHS_GEN = [
    'января', 'февраля', 'марта', 'апреля', 'мая', 'июня',
    'июля', 'августа', 'сентября', 'октября', 'ноября', 'декабря'
  ];

  const uiState = {
    activeTab: 'today',
    dirStateFilter: 'all',
    dirKindFilter: 'all',
    decisionSearch: '',
    answers: {}
  };

  let currentPayload = null;
  let lastSignature = '';
  let noticeTimer = null;

  // ---------- Сохранение пользовательских отметок и отбора ----------
  function loadSavedUiState() {
    try {
      const raw = window.localStorage.getItem(STORAGE_KEY);
      if (!raw) return;
      const parsed = JSON.parse(raw);
      if (!parsed || typeof parsed !== 'object') return;
      if (TABS.includes(parsed.activeTab)) uiState.activeTab = parsed.activeTab;
      if (typeof parsed.dirStateFilter === 'string') uiState.dirStateFilter = parsed.dirStateFilter;
      if (typeof parsed.dirKindFilter === 'string') uiState.dirKindFilter = parsed.dirKindFilter;
      if (typeof parsed.decisionSearch === 'string') uiState.decisionSearch = parsed.decisionSearch;
      if (parsed.answers && typeof parsed.answers === 'object') {
        uiState.answers = Object.assign({}, parsed.answers);
      }
    } catch (_) {
      // На file:// доступ к localStorage может быть ограничен настройками браузера
    }
  }

  function saveUiState() {
    try {
      window.localStorage.setItem(STORAGE_KEY, JSON.stringify(uiState));
    } catch (_) {
      // Игнорируем ограничения хранилища
    }
  }

  function applyHashIfPresent() {
    const raw = decodeURIComponent((window.location.hash || '').replace(/^#/, '')).trim().toLowerCase();
    if (raw && HASH_TO_TAB[raw]) {
      uiState.activeTab = HASH_TO_TAB[raw];
    }
  }

  // ---------- Помощники создания DOM (только текст, никакого innerHTML) ----------
  function el(tag, className, text) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    if (text !== undefined && text !== null) {
      node.textContent = String(text);
    }
    return node;
  }

  function clearNode(node) {
    while (node.firstChild) node.removeChild(node.firstChild);
  }

  function textOrNoData(value) {
    const s = value === undefined || value === null ? '' : String(value).trim();
    if (!s) return el('span', 'no-data', 'нет данных');
    return document.createTextNode(s);
  }

  function appendLabeledValue(parent, label, value) {
    const row = el('div', 'field-row');
    row.appendChild(el('strong', '', label + ': '));
    row.appendChild(textOrNoData(value));
    parent.appendChild(row);
    return row;
  }

  function isNum(n) {
    return typeof n === 'number' && Number.isFinite(n);
  }

  function plural(n, one, few, many) {
    const abs = Math.abs(n) % 100;
    const n1 = abs % 10;
    if (abs > 10 && abs < 20) return many;
    if (n1 > 1 && n1 < 5) return few;
    if (n1 === 1) return one;
    return many;
  }

  function signedCount(n, one, few, many) {
    if (!isNum(n)) return 'нет данных';
    return n + ' ' + plural(n, one, few, many);
  }

  function formatIsoDate(iso) {
    if (!iso || typeof iso !== 'string') return '';
    const trimmed = iso.trim();
    const mDateOnly = trimmed.match(/^(\d{4})-(\d{2})-(\d{2})$/);
    if (mDateOnly) {
      const year = +mDateOnly[1];
      const month = +mDateOnly[2];
      const day = +mDateOnly[3];
      if (month >= 1 && month <= 12) {
        return day + ' ' + MONTHS_GEN[month - 1] + ' ' + year;
      }
      return trimmed;
    }
    const d = new Date(trimmed);
    if (Number.isNaN(d.getTime())) return trimmed;
    const day = d.getDate();
    const month = MONTHS_GEN[d.getMonth()];
    const year = d.getFullYear();
    const hh = String(d.getHours()).padStart(2, '0');
    const mm = String(d.getMinutes()).padStart(2, '0');
    return day + ' ' + month + ' ' + year + ', ' + hh + ':' + mm;
  }

  function stateTone(state) {
    const s = String(state || '').trim().toLowerCase();
    if (s === 'идёт') return 'active';
    if (s === 'ждёт автора' || s === 'сдано' || s === 'на приёмке' || s === 'вернулось') return 'wait';
    if (s === 'принято' || s === 'в main' || s === 'закрыто' || s === 'отвечен') return 'done';
    if (s === 'готово к запуску') return 'ready';
    return 'idle';
  }

  function makeStateBadge(state) {
    const label = state && String(state).trim() ? String(state).trim() : 'нет данных';
    const badge = el('span', 'state-badge', label);
    badge.setAttribute('data-tone', stateTone(label));
    badge.setAttribute('data-state', label);
    return badge;
  }

  function stripOuterBackticks(s) {
    const str = String(s || '').trim();
    if (str.length >= 2 && str.startsWith('`') && str.endsWith('`')) {
      return str.slice(1, -1);
    }
    return str;
  }

  // ---------- Копирование в буфер обмена ----------
  function showCopyNotice(message) {
    const box = document.getElementById('copy-notice');
    if (!box) return;
    box.textContent = message;
    box.hidden = false;
    if (noticeTimer) clearTimeout(noticeTimer);
    noticeTimer = setTimeout(function () {
      box.hidden = true;
    }, 3500);
  }

  function fallbackCopy(text) {
    const area = document.createElement('textarea');
    area.value = text;
    area.setAttribute('readonly', '');
    area.style.position = 'fixed';
    area.style.top = '-9999px';
    area.style.left = '-9999px';
    document.body.appendChild(area);
    area.focus();
    area.select();
    let ok = false;
    try {
      ok = document.execCommand('copy');
    } catch (_) {
      ok = false;
    }
    document.body.removeChild(area);
    return ok;
  }

  function copyToClipboard(text, btn, tempLabel, noticeMessage) {
    const originalText = btn ? btn.textContent : '';
    const finish = function (success) {
      if (success) {
        if (btn && tempLabel) {
          btn.textContent = tempLabel;
          setTimeout(function () {
            btn.textContent = originalText;
          }, 2000);
        }
        showCopyNotice(noticeMessage || 'Скопировано в буфер обмена');
      } else {
        showCopyNotice('Не удалось скопировать в буфер обмена');
      }
    };

    if (window.location.protocol === 'file:') {
      if (fallbackCopy(text)) {
        finish(true);
        return;
      }
    }

    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function' && window.isSecureContext) {
      navigator.clipboard.writeText(text).then(
        function () { finish(true); },
        function () { finish(fallbackCopy(text)); }
      );
    } else {
      finish(fallbackCopy(text));
    }
  }

  // ---------- Помощники для вопросов и ответов ----------
  function extractOptionLetter(optText, index) {
    const s = String(optText || '').trim();
    const m = s.match(/^([А-ЯЁа-яёA-Za-z0-9]+)\s*[.):—–-]/u) || s.match(/^([А-ЯЁа-яёA-Za-z0-9])$/u);
    if (m) return m[1].toLowerCase();
    return RU_LETTERS[index] || String(index + 1);
  }

  function buildAnswerString(openQuestions) {
    const parts = [];
    for (let i = 0; i < openQuestions.length; i++) {
      const q = openQuestions[i];
      const qid = String(q.id || '').trim();
      if (!qid) continue;
      const chosen = uiState.answers[qid];
      if (chosen) {
        parts.push(qid + '-' + chosen);
      }
    }
    return parts.join(', ');
  }

  function findDirectionTitle(directions, dirId, lines) {
    for (let i = 0; i < directions.length; i++) {
      if (directions[i].id === dirId) return directions[i].title;
    }
    if (Array.isArray(lines)) {
      for (let i = 0; i < lines.length; i++) {
        if (lines[i].id === dirId) return lines[i].title;
      }
    }
    return '';
  }

  function formatSourceLabel(directions, lines, sourceId) {
    if (!sourceId) return '';
    for (let i = 0; i < directions.length; i++) {
      if (directions[i].id === sourceId) {
        return directions[i].title ? (directions[i].title + ' (' + sourceId + ')') : sourceId;
      }
    }
    if (Array.isArray(lines)) {
      for (let i = 0; i < lines.length; i++) {
        if (lines[i].id === sourceId) {
          return lines[i].title || sourceId;
        }
      }
    }
    return sourceId;
  }

  function renderQuestionCard(q, directions, lines, fileLinks, onSelectionChange) {
    const qid = String(q.id || '').trim();
    const isAnswered = q.status === 'отвечен';
    const card = el('article', 'question-card');
    card.setAttribute('data-question-id', qid);

    const top = el('div', 'question-top');
    const numText = 'Вопрос ' + (qid || 'без номера');
    top.appendChild(el('span', 'question-num', numText));

    const rightMeta = el('span', 'question-dir');
    if (q.direction) {
      rightMeta.textContent = formatSourceLabel(directions, lines, q.direction);
    } else {
      rightMeta.appendChild(textOrNoData(''));
    }
    top.appendChild(rightMeta);
    card.appendChild(top);

    const qText = el('p', 'question-text');
    qText.appendChild(textOrNoData(q.text));
    card.appendChild(qText);

    const opts = Array.isArray(q.options) ? q.options : [];
    if (opts.length > 0) {
      const list = el('div', 'options-list');
      for (let i = 0; i < opts.length; i++) {
        const optStr = String(opts[i] || '');
        const letter = extractOptionLetter(optStr, i);
        const selected = !isAnswered && uiState.answers[qid] === letter;

        if (isAnswered) {
          const staticRow = el('div', 'option-row');
          staticRow.style.cursor = 'default';
          staticRow.appendChild(el('span', '', optStr));
          list.appendChild(staticRow);
        } else {
          const btn = el('button', 'option-row' + (selected ? ' is-selected' : ''));
          btn.type = 'button';
          btn.setAttribute('data-question-id', qid);
          btn.setAttribute('data-option-letter', letter);
          btn.setAttribute('aria-pressed', selected ? 'true' : 'false');

          const check = el('span', 'option-check', selected ? '✓' : '');
          const labelSpan = el('span', '', optStr);
          btn.appendChild(check);
          btn.appendChild(labelSpan);

          btn.addEventListener('click', function () {
            if (uiState.answers[qid] === letter) {
              delete uiState.answers[qid];
            } else {
              uiState.answers[qid] = letter;
            }
            saveUiState();
            onSelectionChange();
          });
          list.appendChild(btn);
        }
      }
      card.appendChild(list);
    } else {
      const noOpts = el('p', 'dir-sub');
      noOpts.appendChild(el('span', '', 'Варианты: '));
      noOpts.appendChild(textOrNoData(''));
      card.appendChild(noOpts);
    }

    const meta = el('div', 'question-meta');

    const adviceItem = el('span', '');
    adviceItem.appendChild(el('strong', '', 'Совет: '));
    adviceItem.appendChild(textOrNoData(q.advice));
    meta.appendChild(adviceItem);

    const placeItem = el('span', '');
    placeItem.appendChild(el('strong', '', 'Место: '));
    placeItem.appendChild(textOrNoData(q.place));
    meta.appendChild(placeItem);

    const fileItem = el('span', '');
    fileItem.appendChild(el('strong', '', 'Файл: '));
    const rawFile = q.file ? String(q.file).trim() : '';
    if (rawFile) {
      const href = (fileLinks && fileLinks[rawFile]) ? fileLinks[rawFile] : ('../../' + rawFile.replace(/^\/+/, ''));
      const link = el('a', 'file-link', rawFile);
      link.href = href;
      link.target = '_blank';
      link.rel = 'noopener';
      fileItem.appendChild(link);
    } else {
      fileItem.appendChild(textOrNoData(''));
    }
    meta.appendChild(fileItem);

    if (isAnswered) {
      const ansItem = el('span', '');
      ansItem.appendChild(el('strong', '', 'Принятый ответ: '));
      ansItem.appendChild(textOrNoData(q.answer || 'отвечен'));
      meta.appendChild(ansItem);
    }

    card.appendChild(meta);
    return card;
  }

  function renderAnswerComposer(openQuestions, onReset) {
    const box = el('div', 'answer-composer');
    const previewBox = el('div', 'answer-preview-box');
    previewBox.appendChild(el('p', 'answer-label', 'Строка вашего ответа для чата:'));

    const answerStr = buildAnswerString(openQuestions);
    const strNode = el('p', 'answer-string');
    strNode.setAttribute('data-answer-output', 'true');
    if (answerStr) {
      strNode.textContent = answerStr;
    } else {
      strNode.appendChild(el('span', 'no-data', 'отметьте варианты выше — здесь соберётся строка вида «F3-1-а»'));
    }
    previewBox.appendChild(strNode);
    box.appendChild(previewBox);

    const actions = el('div', 'answer-actions');

    const resetBtn = el('button', 'btn', 'Сбросить отметки');
    resetBtn.type = 'button';
    resetBtn.disabled = !answerStr;
    resetBtn.addEventListener('click', function () {
      for (let i = 0; i < openQuestions.length; i++) {
        const id = String(openQuestions[i].id || '').trim();
        if (id) delete uiState.answers[id];
      }
      saveUiState();
      onReset();
    });
    actions.appendChild(resetBtn);

    const copyBtn = el('button', 'btn btn-primary', 'Скопировать ответ');
    copyBtn.type = 'button';
    copyBtn.setAttribute('data-copy-answer', 'true');
    copyBtn.disabled = !answerStr;
    copyBtn.addEventListener('click', function () {
      const current = buildAnswerString(openQuestions);
      if (!current) return;
      copyToClipboard(current, copyBtn, 'Ответ скопирован', 'Скопирован ответ: ' + current);
    });
    actions.appendChild(copyBtn);

    box.appendChild(actions);
    return box;
  }

  // ---------- Вкладки ----------
  function setActiveTab(tabId, updateHash) {
    if (!TABS.includes(tabId)) tabId = 'today';
    uiState.activeTab = tabId;
    saveUiState();

    const buttons = document.querySelectorAll('.tab-btn[data-tab]');
    for (let i = 0; i < buttons.length; i++) {
      const btn = buttons[i];
      const active = btn.getAttribute('data-tab') === tabId;
      btn.classList.toggle('is-active', active);
      btn.setAttribute('aria-current', active ? 'page' : 'false');
    }

    const screens = document.querySelectorAll('.screen[data-screen]');
    for (let i = 0; i < screens.length; i++) {
      const sec = screens[i];
      sec.hidden = sec.getAttribute('data-screen') !== tabId;
    }

    if (updateHash) {
      try {
        history.replaceState(null, '', '#' + tabId);
      } catch (_) {
        // Игнорируем ограничения file:// в старых браузерах
      }
    }
  }

  function setBadge(id, value) {
    const node = document.getElementById(id);
    if (!node) return;
    if (value && value > 0) {
      node.textContent = String(value);
      node.hidden = false;
    } else {
      node.textContent = '';
      node.hidden = true;
    }
  }

  // ---------- Отрисовка ошибки (пункт 7 приёмки) ----------
  function renderError(title, message, detail) {
    const errPanel = document.getElementById('error-panel');
    clearNode(errPanel);
    errPanel.appendChild(el('h2', '', title || 'Не удалось прочитать данные кабинета'));
    errPanel.appendChild(el('p', '', message || 'Файл данных status.json повреждён, пуст или имеет неверный формат.'));
    if (detail) {
      const det = el('p', 'mono', 'Подробности: ' + detail);
      errPanel.appendChild(det);
    }
    errPanel.appendChild(
      el('p', '', 'Чтобы пересобрать файл данных и кабинет, запустите в корне репозитория: node cabinet/build.mjs')
    );
    errPanel.hidden = false;

    const screens = document.querySelectorAll('.screen[data-screen]');
    for (let i = 0; i < screens.length; i++) {
      clearNode(screens[i]);
      screens[i].hidden = true;
    }
  }

  // ---------- Экран 1: Сегодня ----------
  function renderTodayScreen(container, st, fileLinks, rerenderQuestionsEverywhere) {
    clearNode(container);

    const directions = Array.isArray(st.directions) ? st.directions : [];
    const lines = Array.isArray(st.lines) ? st.lines : [];
    const questions = Array.isArray(st.questions) ? st.questions : [];
    const packages = Array.isArray(st.packages) ? st.packages : [];
    const warnings = Array.isArray(st.warnings) ? st.warnings : [];
    const totals = st.totals && typeof st.totals === 'object' ? st.totals : {};
    const git = st.git && typeof st.git === 'object' ? st.git : {};

    const openQuestions = questions.filter(function (q) { return q && q.status !== 'отвечен'; });
    const waitingPackages = packages.filter(function (p) { return p && p.status === 'сдано'; });

    const header = el('div', 'screen-header');
    header.appendChild(el('h2', 'screen-title', 'Сегодня'));
    if (openQuestions.length === 0 && waitingPackages.length === 0 && warnings.length === 0) {
      header.appendChild(el('p', 'screen-lead', 'Сейчас ждать нечего: открытых вопросов, сдач на приёмке и предупреждений нет.'));
    } else {
      header.appendChild(el('p', 'screen-lead', 'Вопросы, ожидающие вашего решения, новые сдачи на приёмку и сводка хода работ.'));
    }
    container.appendChild(header);

    const layout = el('div', 'today-layout');
    const mainCol = el('div', 'today-main');

    // 1. Вопросы, которые ждут автора
    const qBlock = el('div', 'today-block');
    qBlock.appendChild(
      el('h3', 'section-heading', 'Вопросы, которые ждут вашего решения (' + signedCount(openQuestions.length, 'вопрос', 'вопроса', 'вопросов') + ')')
    );
    if (openQuestions.length === 0) {
      qBlock.appendChild(el('p', 'calm-empty', 'Ждать нечего — открытых вопросов к автору сейчас нет.'));
    } else {
      for (let i = 0; i < openQuestions.length; i++) {
        qBlock.appendChild(renderQuestionCard(openQuestions[i], directions, lines, fileLinks, rerenderQuestionsEverywhere));
      }
      qBlock.appendChild(renderAnswerComposer(openQuestions, rerenderQuestionsEverywhere));
    }
    mainCol.appendChild(qBlock);

    // 2. Сдачи, ждущие приёмки
    const pBlock = el('div', 'today-block');
    pBlock.appendChild(
      el('h3', 'section-heading', 'Сдачи, ждущие приёмки (' + signedCount(waitingPackages.length, 'сдача', 'сдачи', 'сдач') + ')')
    );
    if (waitingPackages.length === 0) {
      pBlock.appendChild(el('p', 'calm-empty', 'Сдач, ожидающих приёмки, сейчас нет.'));
    } else {
      for (let i = 0; i < waitingPackages.length; i++) {
        const p = waitingPackages[i];
        const card = el('div', 'panel');
        const top = el('div', 'dir-top');
        const titleNode = el('h4', 'dir-title');
        titleNode.appendChild(textOrNoData(p.title || p.folder));
        top.appendChild(titleNode);
        top.appendChild(makeStateBadge(p.status));
        card.appendChild(top);

        const fields = el('div', 'dir-fields');
        appendLabeledValue(fields, 'Папка сдачи', p.folder);
        const dirTitle = findDirectionTitle(directions, p.direction);
        appendLabeledValue(fields, 'Направление', dirTitle ? (dirTitle + ' (' + p.direction + ')') : p.direction);
        appendLabeledValue(fields, 'Кто сдал', p.from);
        appendLabeledValue(fields, 'Дата сдачи', p.date ? formatIsoDate(p.date) : '');
        const filesArr = Array.isArray(p.files) ? p.files : [];
        appendLabeledValue(fields, 'Файлов в сдаче', signedCount(filesArr.length, 'файл', 'файла', 'файлов'));
        card.appendChild(fields);
        pBlock.appendChild(card);
      }
    }
    mainCol.appendChild(pBlock);

    // 3. Предупреждения
    const wBlock = el('div', 'today-block');
    wBlock.appendChild(
      el('h3', 'section-heading', 'Предупреждения проверки (' + signedCount(warnings.length, 'замечание', 'замечания', 'замечаний') + ')')
    );
    if (warnings.length === 0) {
      wBlock.appendChild(el('p', 'calm-empty', 'Предупреждений нет.'));
    } else {
      const panel = el('div', 'panel');
      const ul = el('ul', 'warning-list');
      for (let i = 0; i < warnings.length; i++) {
        ul.appendChild(el('li', '', String(warnings[i])));
      }
      panel.appendChild(ul);
      wBlock.appendChild(panel);
    }
    mainCol.appendChild(wBlock);

    layout.appendChild(mainCol);

    // Рядом четыре числа: прочитано файлов, принято карточек, направлений в работе, коммитов до main
    const sideCol = el('aside', 'today-aside');
    sideCol.appendChild(el('h3', 'section-heading', 'Четыре главных показателя'));
    const stack = el('div', 'stat-stack');

    // Число 1: прочитано файлов
    const cFiles = el('div', 'stat-card');
    cFiles.appendChild(el('p', 'stat-label', 'Прочитано файлов целиком'));
    if (isNum(totals.read) && isNum(totals.files)) {
      cFiles.appendChild(el('p', 'stat-value', totals.read + ' из ' + totals.files + ' ' + plural(totals.files, 'файла', 'файлов', 'файлов')));
      cFiles.appendChild(
        el('p', 'stat-note', isNum(totals.partly) ? ('ещё ' + signedCount(totals.partly, 'файл сверен', 'файла сверено', 'файлов сверено') + ' частично') : 'данные о частичной сверке отсутствуют')
      );
    } else {
      cFiles.appendChild(el('p', 'stat-value no-data', 'нет данных'));
    }
    stack.appendChild(cFiles);

    // Число 2: принято карточек
    const cCards = el('div', 'stat-card');
    cCards.appendChild(el('p', 'stat-label', 'Принято карточек файлов'));
    if (isNum(totals.cards_accepted)) {
      const denom = isNum(totals.files) ? (' из ' + totals.files + ' ' + plural(totals.files, 'файла', 'файлов', 'файлов')) : '';
      cCards.appendChild(el('p', 'stat-value', signedCount(totals.cards_accepted, 'карточка', 'карточки', 'карточек') + denom));
      cCards.appendChild(
        el('p', 'stat-note', isNum(totals.cards_draft) ? ('черновиков карточек: ' + totals.cards_draft) : 'черновики: нет данных')
      );
    } else {
      cCards.appendChild(el('p', 'stat-value no-data', 'нет данных'));
    }
    stack.appendChild(cCards);

    // Число 3: направлений в работе
    const cDirs = el('div', 'stat-card');
    cDirs.appendChild(el('p', 'stat-label', 'Направлений в работе'));
    if (directions.length > 0) {
      const runningCount = directions.filter(function (d) { return d && d.state === 'идёт'; }).length;
      const reviewCount = directions.filter(function (d) { return d && (d.state === 'на приёмке' || d.state === 'ждёт автора'); }).length;
      const readyCount = directions.filter(function (d) { return d && d.state === 'готово к запуску'; }).length;
      const activeTotal = runningCount + reviewCount;
      cDirs.appendChild(
        el('p', 'stat-value', activeTotal + ' из ' + directions.length + ' ' + plural(directions.length, 'направления', 'направлений', 'направлений'))
      );
      const breakdown = 'идёт: ' + runningCount + (reviewCount ? (', на приёмке и у автора: ' + reviewCount) : '') + ', готово к запуску: ' + readyCount;
      cDirs.appendChild(el('p', 'stat-note', breakdown));
    } else {
      cDirs.appendChild(el('p', 'stat-value no-data', 'нет данных'));
    }
    stack.appendChild(cDirs);

    // Число 4: коммитов до main
    const cGit = el('div', 'stat-card');
    cGit.appendChild(el('p', 'stat-label', 'Коммитов до ветки main'));
    if (isNum(git.ahead_of_main)) {
      cGit.appendChild(
        el('p', 'stat-value', signedCount(git.ahead_of_main, 'коммит', 'коммита', 'коммитов') + ' впереди main')
      );
      const branchNote = git.branch ? ('рабочая ветка: ' + git.branch) : 'рабочая ветка: нет данных';
      cGit.appendChild(el('p', 'stat-note', branchNote));
    } else {
      cGit.appendChild(el('p', 'stat-value no-data', 'нет данных'));
    }
    stack.appendChild(cGit);

    sideCol.appendChild(stack);
    layout.appendChild(sideCol);
    container.appendChild(layout);
  }

  // ---------- Экран 2: Направления ----------
  function renderDirectionMetrics(d) {
    const box = el('div', 'progress-box');
    const m = d.metrics && typeof d.metrics === 'object' ? d.metrics : {};

    if (d.kind === 'код' && isNum(m.files)) {
      const total = m.files;
      const read = isNum(m.read) ? m.read : 0;
      const partly = isNum(m.partly) ? m.partly : 0;
      const untouched = Math.max(0, total - read - partly);

      const pRead = total > 0 ? (100 * read / total) : 0;
      const pPartly = total > 0 ? (100 * partly / total) : 0;
      const pRest = Math.max(0, 100 - pRead - pPartly);

      const track = el('div', 'progress-track');
      track.setAttribute('role', 'img');
      track.setAttribute(
        'aria-label',
        'Прочитано целиком ' + read + ' из ' + total + ' файлов, сверено частично ' + partly + ', не тронуто ' + untouched
      );

      const segRead = el('div', 'progress-seg-read');
      segRead.style.width = pRead.toFixed(2) + '%';
      const segPartly = el('div', 'progress-seg-partly');
      segPartly.style.width = pPartly.toFixed(2) + '%';
      const segRest = el('div', 'progress-seg-rest');
      segRest.style.width = pRest.toFixed(2) + '%';

      track.appendChild(segRead);
      track.appendChild(segPartly);
      track.appendChild(segRest);
      box.appendChild(track);

      const legend = el('div', 'progress-legend');

      const i1 = el('span', 'legend-item');
      i1.appendChild(el('span', 'legend-swatch swatch-read'));
      i1.appendChild(el('span', '', 'Прочитано целиком: ' + read + ' из ' + total + ' файлов'));
      legend.appendChild(i1);

      const i2 = el('span', 'legend-item');
      i2.appendChild(el('span', 'legend-swatch swatch-partly'));
      i2.appendChild(el('span', '', 'Сверено частично: ' + partly + ' из ' + total + ' файлов'));
      legend.appendChild(i2);

      const i3 = el('span', 'legend-item');
      i3.appendChild(el('span', 'legend-swatch swatch-rest'));
      i3.appendChild(el('span', '', 'Не тронуто: ' + untouched + ' из ' + total + ' файлов'));
      legend.appendChild(i3);

      const cards = m.cards && typeof m.cards === 'object' ? m.cards : null;
      if (cards && isNum(cards['принята'])) {
        const cardsText = 'Карточек принято: ' + cards['принята'] + ' из ' + total + ' карточек' +
          (cards['черновик'] ? (', черновиков: ' + cards['черновик']) : '') +
          (cards['заготовка'] ? (', заготовок: ' + cards['заготовка']) : '');
        legend.appendChild(el('span', 'legend-item', cardsText));
      }

      box.appendChild(legend);
      return box;
    }

    if (d.kind === 'том' && isNum(m.chapters)) {
      const records = isNum(m.records) ? m.records : 0;
      const ok = isNum(m.ok) ? m.ok : 0;
      const open = isNum(m.open) ? m.open : 0;

      if (records > 0) {
        const track = el('div', 'progress-track');
        const pOk = 100 * ok / records;
        const segOk = el('div', 'progress-seg-read');
        segOk.style.width = pOk.toFixed(2) + '%';
        track.appendChild(segOk);
        box.appendChild(track);
      }

      const legend = el('div', 'progress-legend');
      legend.appendChild(el('span', 'legend-item', signedCount(m.chapters, 'глава', 'главы', 'глав')));
      legend.appendChild(el('span', 'legend-item', 'Записей ведомости: ' + records));
      legend.appendChild(el('span', 'legend-item', 'Закрыто: ' + ok + ' из ' + records + ' записей'));
      legend.appendChild(el('span', 'legend-item', 'Не закрыто: ' + open + ' ' + plural(open, 'запись', 'записи', 'записей')));
      box.appendChild(legend);
      return box;
    }

    if (d.kind === 'база' && isNum(m.cards)) {
      const mismatch = isNum(m.qed_mismatch) ? m.qed_mismatch : 0;
      const empty = isNum(m.qed_empty) ? m.qed_empty : 0;
      const missing = isNum(m.missing) ? m.missing : 0;
      const clean = Math.max(0, m.cards - mismatch - empty);

      if (m.cards > 0) {
        const track = el('div', 'progress-track');
        const segOk = el('div', 'progress-seg-read');
        segOk.style.width = (100 * clean / m.cards).toFixed(2) + '%';
        track.appendChild(segOk);
        box.appendChild(track);
      }

      const legend = el('div', 'progress-legend');
      legend.appendChild(el('span', 'legend-item', 'В базе: ' + signedCount(m.cards, 'карточка', 'карточки', 'карточек')));
      legend.appendChild(el('span', 'legend-item', 'Счёт Qed расходится: ' + signedCount(mismatch, 'файл', 'файла', 'файлов')));
      legend.appendChild(el('span', 'legend-item', 'Поле Qed пусто: ' + signedCount(empty, 'файл', 'файла', 'файлов')));
      legend.appendChild(el('span', 'legend-item', 'Нет карточки в базе: ' + signedCount(missing, 'файл', 'файла', 'файлов')));
      box.appendChild(legend);
      return box;
    }

    if (isNum(m.percent)) {
      const track = el('div', 'progress-track');
      const seg = el('div', 'progress-seg-read');
      seg.style.width = Math.max(0, Math.min(100, m.percent)) + '%';
      track.appendChild(seg);
      box.appendChild(track);
      box.appendChild(el('div', 'progress-legend', 'Выполнено: ' + m.percent + '%'));
      return box;
    }

    const row = el('div', 'progress-legend');
    row.appendChild(el('span', '', 'Полоса хода: '));
    row.appendChild(el('span', 'no-data', 'нет данных'));
    box.appendChild(row);
    return box;
  }

  function renderDirectionsScreen(container, st, briefs) {
    clearNode(container);

    const directions = Array.isArray(st.directions) ? st.directions : [];

    const header = el('div', 'screen-header');
    header.appendChild(el('h2', 'screen-title', 'Направления аудита'));
    header.appendChild(el('p', 'screen-lead', 'Все ' + signedCount(directions.length, 'направление', 'направления', 'направлений') + ' общего плана: состояние, исполнители, полоса хода и текст поручения для запуска чата.'));
    container.appendChild(header);

    // Сбор значений отбора
    const statesSet = [];
    const kindsSet = [];
    for (let i = 0; i < directions.length; i++) {
      const d = directions[i];
      const stVal = d.state || 'нет данных';
      const kVal = d.kind || 'нет данных';
      if (!statesSet.includes(stVal)) statesSet.push(stVal);
      if (!kindsSet.includes(kVal)) kindsSet.push(kVal);
    }

    if (uiState.dirStateFilter !== 'all' && !statesSet.includes(uiState.dirStateFilter)) {
      uiState.dirStateFilter = 'all';
    }
    if (uiState.dirKindFilter !== 'all' && !kindsSet.includes(uiState.dirKindFilter)) {
      uiState.dirKindFilter = 'all';
    }

    const bar = el('div', 'filters-bar');

    // Отбор по состоянию
    const gState = el('div', 'filter-group');
    const lblState = el('label', 'filter-label', 'Состояние:');
    lblState.setAttribute('for', 'filter-dir-state');
    const selState = el('select', 'filter-select');
    selState.id = 'filter-dir-state';
    const optAllState = el('option', '', 'Все состояния (' + directions.length + ')');
    optAllState.value = 'all';
    selState.appendChild(optAllState);
    for (let i = 0; i < statesSet.length; i++) {
      const sName = statesSet[i];
      const cnt = directions.filter(function (d) { return (d.state || 'нет данных') === sName; }).length;
      const opt = el('option', '', sName + ' (' + cnt + ')');
      opt.value = sName;
      selState.appendChild(opt);
    }
    selState.value = uiState.dirStateFilter;
    gState.appendChild(lblState);
    gState.appendChild(selState);
    bar.appendChild(gState);

    // Отбор по виду
    const gKind = el('div', 'filter-group');
    const lblKind = el('label', 'filter-label', 'Вид работы:');
    lblKind.setAttribute('for', 'filter-dir-kind');
    const selKind = el('select', 'filter-select');
    selKind.id = 'filter-dir-kind';
    const optAllKind = el('option', '', 'Все виды (' + directions.length + ')');
    optAllKind.value = 'all';
    selKind.appendChild(optAllKind);
    for (let i = 0; i < kindsSet.length; i++) {
      const kName = kindsSet[i];
      const cnt = directions.filter(function (d) { return (d.kind || 'нет данных') === kName; }).length;
      const humanKind = KIND_LABELS[kName] || kName;
      const opt = el('option', '', humanKind + ' (' + cnt + ')');
      opt.value = kName;
      selKind.appendChild(opt);
    }
    selKind.value = uiState.dirKindFilter;
    gKind.appendChild(lblKind);
    gKind.appendChild(selKind);
    bar.appendChild(gKind);

    const resetFilterBtn = el('button', 'btn', 'Показать все');
    resetFilterBtn.type = 'button';
    bar.appendChild(resetFilterBtn);

    const summaryNode = el('span', 'filter-summary');
    bar.appendChild(summaryNode);
    container.appendChild(bar);

    const emptyFiltered = el('p', 'calm-empty', 'По выбранным условиям отбора направлений не найдено.');
    emptyFiltered.hidden = true;
    container.appendChild(emptyFiltered);

    const grid = el('div', 'directions-grid');
    const cardEntries = [];

    for (let i = 0; i < directions.length; i++) {
      const d = directions[i];
      const card = el('article', 'dir-card');
      card.setAttribute('data-direction-id', d.id || '');
      card.setAttribute('data-state', d.state || 'нет данных');
      card.setAttribute('data-kind', d.kind || 'нет данных');

      const top = el('div', 'dir-top');
      const titleBox = el('div', '');
      titleBox.appendChild(el('h3', 'dir-title', d.title || 'Без названия'));
      const kindHuman = KIND_LABELS[d.kind] || d.kind || 'нет данных';
      titleBox.appendChild(el('p', 'dir-sub', 'Направление ' + (d.id || '—') + ' · ' + kindHuman));
      top.appendChild(titleBox);
      top.appendChild(makeStateBadge(d.state));
      card.appendChild(top);

      const roles = el('div', 'dir-roles');
      roles.appendChild(el('strong', '', 'Пишет: '));
      roles.appendChild(textOrNoData(d.primary));
      roles.appendChild(el('span', '', ' · '));
      roles.appendChild(el('strong', '', 'Принимает: '));
      roles.appendChild(textOrNoData(d.acceptor));
      card.appendChild(roles);

      if (d.about) {
        card.appendChild(el('p', 'dir-about', d.about));
      }

      card.appendChild(renderDirectionMetrics(d));

      const fields = el('div', 'dir-fields');
      appendLabeledValue(fields, 'Сейчас', d.now);
      appendLabeledValue(fields, 'Дальше', d.next);
      if (d.waiting && String(d.waiting).trim()) {
        appendLabeledValue(fields, 'Ждёт', d.waiting);
      }
      if (Array.isArray(d.claims) && d.claims.length > 0) {
        appendLabeledValue(fields, 'Взято в работу', signedCount(d.claims.length, 'файл', 'файла', 'файлов') + ' (' + d.claims.join(', ') + ')');
      }
      if (Array.isArray(d.undelivered) && d.undelivered.length > 0) {
        appendLabeledValue(fields, 'Изменено в общей папке без сдачи', d.undelivered.join('; '));
      }
      card.appendChild(fields);

      const footer = el('div', 'dir-footer');
      const upd = el('span', 'dir-updated');
      upd.appendChild(el('span', '', 'Обновлено: '));
      if (d.updated && String(d.updated).trim()) {
        const who = d.by ? (' · ' + d.by) : '';
        upd.appendChild(document.createTextNode(formatIsoDate(d.updated) + who));
      } else {
        upd.appendChild(textOrNoData(''));
      }
      footer.appendChild(upd);

      const briefText = briefs && typeof briefs[d.id] === 'string' ? briefs[d.id].trim() : '';
      const copyBtn = el('button', 'btn', briefText ? 'Скопировать поручение' : 'Поручение: нет данных');
      copyBtn.type = 'button';
      copyBtn.disabled = !briefText;
      copyBtn.setAttribute('data-copy-brief', d.id || '');
      if (briefText) {
        copyBtn.addEventListener('click', function () {
          copyToClipboard(
            briefText,
            copyBtn,
            'Поручение скопировано',
            'Поручение для направления ' + d.id + ' («' + d.title + '») скопировано в буфер'
          );
        });
      }
      footer.appendChild(copyBtn);
      card.appendChild(footer);

      grid.appendChild(card);
      cardEntries.push({ node: card, state: d.state || 'нет данных', kind: d.kind || 'нет данных' });
    }

    container.appendChild(grid);

    function applyDirectionFilters() {
      let shown = 0;
      for (let i = 0; i < cardEntries.length; i++) {
        const item = cardEntries[i];
        const okState = uiState.dirStateFilter === 'all' || item.state === uiState.dirStateFilter;
        const okKind = uiState.dirKindFilter === 'all' || item.kind === uiState.dirKindFilter;
        const visible = okState && okKind;
        item.node.hidden = !visible;
        if (visible) shown++;
      }
      summaryNode.textContent = 'Показано: ' + shown + ' из ' + directions.length + ' ' + plural(directions.length, 'направления', 'направлений', 'направлений');
      resetFilterBtn.hidden = (uiState.dirStateFilter === 'all' && uiState.dirKindFilter === 'all');
      emptyFiltered.hidden = shown > 0 || directions.length === 0;
    }

    selState.addEventListener('change', function () {
      uiState.dirStateFilter = selState.value;
      saveUiState();
      applyDirectionFilters();
    });

    selKind.addEventListener('change', function () {
      uiState.dirKindFilter = selKind.value;
      saveUiState();
      applyDirectionFilters();
    });

    resetFilterBtn.addEventListener('click', function () {
      uiState.dirStateFilter = 'all';
      uiState.dirKindFilter = 'all';
      selState.value = 'all';
      selKind.value = 'all';
      saveUiState();
      applyDirectionFilters();
    });

    applyDirectionFilters();
  }

  // ---------- Экран 3: Вопросы ----------
  function renderQuestionsScreen(container, st, fileLinks, rerenderQuestionsEverywhere) {
    clearNode(container);

    const directions = Array.isArray(st.directions) ? st.directions : [];
    const lines = Array.isArray(st.lines) ? st.lines : [];
    const questions = Array.isArray(st.questions) ? st.questions : [];
    const openQuestions = questions.filter(function (q) { return q && q.status !== 'отвечен'; });
    const answeredQuestions = questions.filter(function (q) { return q && q.status === 'отвечен'; });

    const header = el('div', 'screen-header');
    header.appendChild(el('h2', 'screen-title', 'Вопросы к автору'));
    header.appendChild(el('p', 'screen-lead', 'Отметьте выбранные варианты — внизу соберётся готовая строка ответа для копирования в чат.'));
    container.appendChild(header);

    const openSection = el('div', 'today-block');
    openSection.appendChild(
      el('h3', 'section-heading', 'Открытые вопросы (' + signedCount(openQuestions.length, 'вопрос', 'вопроса', 'вопросов') + ')')
    );

    if (openQuestions.length === 0) {
      openSection.appendChild(el('p', 'calm-empty', 'Открытых вопросов к автору сейчас нет.'));
    } else {
      for (let i = 0; i < openQuestions.length; i++) {
        openSection.appendChild(renderQuestionCard(openQuestions[i], directions, lines, fileLinks, rerenderQuestionsEverywhere));
      }
      openSection.appendChild(renderAnswerComposer(openQuestions, rerenderQuestionsEverywhere));
    }
    container.appendChild(openSection);

    if (answeredQuestions.length > 0) {
      const ansSection = el('div', 'today-block');
      ansSection.appendChild(
        el('h3', 'section-heading', 'Уже отвеченные вопросы (' + signedCount(answeredQuestions.length, 'вопрос', 'вопроса', 'вопросов') + ')')
      );
      for (let i = 0; i < answeredQuestions.length; i++) {
        ansSection.appendChild(renderQuestionCard(answeredQuestions[i], directions, lines, fileLinks, rerenderQuestionsEverywhere));
      }
      container.appendChild(ansSection);
    }
  }

  // ---------- Экран 4: Сдачи ----------
  function renderPackagesScreen(container, st) {
    clearNode(container);

    const packages = Array.isArray(st.packages) ? st.packages : [];
    const directions = Array.isArray(st.directions) ? st.directions : [];

    const header = el('div', 'screen-header');
    header.appendChild(el('h2', 'screen-title', 'Сдачи по этапам'));
    header.appendChild(
      el('p', 'screen-lead', 'Всего в реестре: ' + signedCount(packages.length, 'сдача', 'сдачи', 'сдач') + '. Путь каждой сдачи — от подготовки до отправки в main.')
    );
    container.appendChild(header);

    const board = el('div', 'packages-board');
    const knownKeys = PACKAGE_COLUMNS.map(function (c) { return c.key; });

    for (let c = 0; c < PACKAGE_COLUMNS.length; c++) {
      const colDef = PACKAGE_COLUMNS[c];
      const items = packages.filter(function (p) { return p && p.status === colDef.key; });

      const col = el('div', 'board-col');
      col.setAttribute('data-package-column', colDef.key);

      const colHead = el('div', 'board-col-header');
      colHead.appendChild(el('h3', 'board-col-title', colDef.title));
      colHead.appendChild(el('span', 'board-col-count', String(items.length)));
      col.appendChild(colHead);

      if (items.length === 0) {
        col.appendChild(el('p', 'board-empty', 'Нет сдач'));
      } else {
        for (let i = 0; i < items.length; i++) {
          col.appendChild(renderPackageCard(items[i], directions));
        }
      }
      board.appendChild(col);
    }
    container.appendChild(board);

    // Если встретился статус вне 6 основных колонок (например, «вернулось»)
    const otherItems = packages.filter(function (p) { return p && !knownKeys.includes(p.status); });
    if (otherItems.length > 0) {
      const extraBlock = el('div', 'today-block');
      extraBlock.style.marginTop = '20px';
      extraBlock.appendChild(el('h3', 'section-heading', 'Прочие статусы (возвращено на доработку)'));
      for (let i = 0; i < otherItems.length; i++) {
        extraBlock.appendChild(renderPackageCard(otherItems[i], directions));
      }
      container.appendChild(extraBlock);
    }
  }

  function renderPackageCard(p, directions) {
    const card = el('article', 'pkg-card');
    const title = el('p', 'pkg-title');
    title.appendChild(textOrNoData(p.title || p.folder));
    card.appendChild(title);

    if (p.folder) {
      card.appendChild(el('p', 'pkg-code', p.folder));
    }

    const dirTitle = findDirectionTitle(directions, p.direction);
    const dirLine = el('p', 'pkg-meta');
    dirLine.appendChild(el('strong', '', 'Направление: '));
    dirLine.appendChild(textOrNoData(dirTitle ? (p.direction + ' — ' + dirTitle) : p.direction));
    card.appendChild(dirLine);

    const fromLine = el('p', 'pkg-meta');
    fromLine.appendChild(el('strong', '', 'От: '));
    fromLine.appendChild(textOrNoData(p.from));
    card.appendChild(fromLine);

    const dateLine = el('p', 'pkg-meta');
    dateLine.appendChild(el('strong', '', 'Дата: '));
    dateLine.appendChild(textOrNoData(p.date ? formatIsoDate(p.date) : ''));
    card.appendChild(dateLine);

    const filesCount = Array.isArray(p.files) ? p.files.length : null;
    const filesLine = el('p', 'pkg-meta');
    filesLine.appendChild(el('strong', '', 'Объём: '));
    filesLine.appendChild(textOrNoData(isNum(filesCount) ? signedCount(filesCount, 'файл', 'файла', 'файлов') : ''));
    card.appendChild(filesLine);

    if (p.accepted) {
      const accLine = el('p', 'pkg-meta');
      accLine.appendChild(el('strong', '', 'Принято: '));
      accLine.appendChild(document.createTextNode(formatIsoDate(p.accepted)));
      card.appendChild(accLine);
    }

    if (p.commit) {
      const comLine = el('p', 'pkg-meta');
      comLine.appendChild(el('strong', '', 'Коммит: '));
      comLine.appendChild(el('span', 'mono', p.commit));
      card.appendChild(comLine);
    }

    return card;
  }

  // ---------- Экран 5: Решения автора ----------
  function renderDecisionsScreen(container, st) {
    clearNode(container);

    const directions = Array.isArray(st.directions) ? st.directions : [];
    const lines = Array.isArray(st.lines) ? st.lines : [];

    const allDecisions = [];
    for (let i = 0; i < directions.length; i++) {
      const d = directions[i];
      const decs = Array.isArray(d.decisions) ? d.decisions : [];
      for (let j = 0; j < decs.length; j++) {
        const item = decs[j];
        if (!item) continue;
        allDecisions.push({
          date: item.date ? String(item.date).trim() : '',
          quote: item.quote ? String(item.quote) : '',
          about: item.about ? String(item.about) : '',
          sourceId: d.id || '',
          sourceTitle: d.title || ''
        });
      }
    }
    for (let i = 0; i < lines.length; i++) {
      const l = lines[i];
      const decs = Array.isArray(l.decisions) ? l.decisions : [];
      for (let j = 0; j < decs.length; j++) {
        const item = decs[j];
        if (!item) continue;
        allDecisions.push({
          date: item.date ? String(item.date).trim() : '',
          quote: item.quote ? String(item.quote) : '',
          about: item.about ? String(item.about) : '',
          sourceId: l.id || '',
          sourceTitle: l.title || ''
        });
      }
    }

    // Сортировка по дате от новых к более ранним
    allDecisions.sort(function (a, b) {
      if (a.date === b.date) return 0;
      if (!a.date) return 1;
      if (!b.date) return -1;
      return b.date.localeCompare(a.date);
    });

    const header = el('div', 'screen-header');
    header.appendChild(el('h2', 'screen-title', 'Решения автора'));
    header.appendChild(
      el('p', 'screen-lead', 'Дословные записи решений и пояснений автора по всем направлениям (' + signedCount(allDecisions.length, 'запись', 'записи', 'записей') + ').')
    );
    container.appendChild(header);

    const bar = el('div', 'filters-bar');
    const gSearch = el('div', 'filter-group');
    gSearch.style.flex = '1 1 320px';
    const lbl = el('label', 'filter-label', 'Поиск:');
    lbl.setAttribute('for', 'decisions-search-input');
    const input = el('input', 'search-input');
    input.type = 'search';
    input.id = 'decisions-search-input';
    input.placeholder = 'Слова из цитаты, тема, дата или направление…';
    input.value = uiState.decisionSearch;
    gSearch.appendChild(lbl);
    gSearch.appendChild(input);
    bar.appendChild(gSearch);

    const clearBtn = el('button', 'btn', 'Очистить');
    clearBtn.type = 'button';
    bar.appendChild(clearBtn);

    const countInfo = el('span', 'filter-summary');
    bar.appendChild(countInfo);
    container.appendChild(bar);

    const resultsBox = el('div', '');
    container.appendChild(resultsBox);

    function renderFilteredDecisions() {
      clearNode(resultsBox);
      const query = uiState.decisionSearch.trim().toLowerCase();
      clearBtn.hidden = !query;

      if (allDecisions.length === 0) {
        countInfo.textContent = 'Записей: 0';
        resultsBox.appendChild(el('p', 'calm-empty', 'Записанных решений автора в файлах состояний пока нет.'));
        return;
      }

      const matched = allDecisions.filter(function (item) {
        if (!query) return true;
        const hay = (item.quote + '\n' + item.about + '\n' + item.date + '\n' + item.sourceId + '\n' + item.sourceTitle).toLowerCase();
        return hay.includes(query);
      });

      countInfo.textContent = 'Показано: ' + matched.length + ' из ' + allDecisions.length + ' ' + plural(allDecisions.length, 'записи', 'записей', 'записей');

      if (matched.length === 0) {
        resultsBox.appendChild(el('p', 'calm-empty', 'По запросу «' + uiState.decisionSearch.trim() + '» записей не найдено.'));
        return;
      }

      // Группировка по датам
      const groups = [];
      let currentGroup = null;
      for (let i = 0; i < matched.length; i++) {
        const item = matched[i];
        const dateKey = item.date || 'нет данных';
        if (!currentGroup || currentGroup.dateKey !== dateKey) {
          currentGroup = { dateKey: dateKey, items: [] };
          groups.push(currentGroup);
        }
        currentGroup.items.push(item);
      }

      for (let g = 0; g < groups.length; g++) {
        const grp = groups[g];
        const groupBox = el('div', 'decisions-date-group');
        const headingText = grp.dateKey === 'нет данных'
          ? 'Дата: нет данных'
          : (formatIsoDate(grp.dateKey) + ' (' + signedCount(grp.items.length, 'запись', 'записи', 'записей') + ')');
        groupBox.appendChild(el('h3', 'section-heading', headingText));

        for (let i = 0; i < grp.items.length; i++) {
          const rec = grp.items[i];
          const card = el('article', 'decision-card');

          const quoteP = el('p', 'decision-quote');
          if (rec.quote && rec.quote.trim()) {
            quoteP.textContent = '«' + rec.quote + '»';
          } else {
            quoteP.appendChild(textOrNoData(''));
          }
          card.appendChild(quoteP);

          const meta = el('div', 'decision-meta');
          const aboutSpan = el('span', '');
          aboutSpan.appendChild(el('strong', '', 'К чему относится: '));
          aboutSpan.appendChild(textOrNoData(rec.about));
          meta.appendChild(aboutSpan);

          const dirSpan = el('span', '');
          dirSpan.appendChild(el('strong', '', 'Направление: '));
          const dirLabel = rec.sourceTitle ? (rec.sourceTitle + ' (' + rec.sourceId + ')') : rec.sourceId;
          dirSpan.appendChild(textOrNoData(dirLabel));
          meta.appendChild(dirSpan);

          card.appendChild(meta);
          groupBox.appendChild(card);
        }

        resultsBox.appendChild(groupBox);
      }
    }

    input.addEventListener('input', function () {
      uiState.decisionSearch = input.value;
      saveUiState();
      renderFilteredDecisions();
    });

    clearBtn.addEventListener('click', function () {
      uiState.decisionSearch = '';
      input.value = '';
      saveUiState();
      renderFilteredDecisions();
      input.focus();
    });

    renderFilteredDecisions();
  }

  // ---------- Экран 6: Общая папка ----------
  function renderRepoScreen(container, st, fileLinks) {
    clearNode(container);

    const git = st.git && typeof st.git === 'object' ? st.git : {};
    const mail = Array.isArray(st.mail) ? st.mail : [];

    const header = el('div', 'screen-header');
    header.appendChild(el('h2', 'screen-title', 'Общая папка репозитория'));
    header.appendChild(el('p', 'screen-lead', 'Состояние рабочей ветки относительно main, последние коммиты, незакоммиченные файлы по владельцам и почта между чатами.'));
    container.appendChild(header);

    const summary = el('div', 'repo-summary-grid');

    const cBranch = el('div', 'stat-card');
    cBranch.appendChild(el('p', 'stat-label', 'Рабочая ветка'));
    cBranch.appendChild(el('p', 'stat-value mono', git.branch || 'нет данных'));
    cBranch.appendChild(el('p', 'stat-note', 'вершина: ' + (git.head || 'нет данных')));
    summary.appendChild(cBranch);

    const cMain = el('div', 'stat-card');
    cMain.appendChild(el('p', 'stat-label', 'Основная ветка main'));
    cMain.appendChild(el('p', 'stat-value mono', git.main || 'нет данных'));
    cMain.appendChild(el('p', 'stat-note', 'удалённый ориентир origin/main'));
    summary.appendChild(cMain);

    const cAhead = el('div', 'stat-card');
    cAhead.appendChild(el('p', 'stat-label', 'Опережение main'));
    cAhead.appendChild(
      el('p', 'stat-value', isNum(git.ahead_of_main) ? (signedCount(git.ahead_of_main, 'коммит', 'коммита', 'коммитов') + ' впереди main') : 'нет данных')
    );
    cAhead.appendChild(el('p', 'stat-note', 'готово в рабочей ветке до переноса в main'));
    summary.appendChild(cAhead);

    const cUnpushed = el('div', 'stat-card');
    cUnpushed.appendChild(el('p', 'stat-label', 'Не отправлено на сервер'));
    cUnpushed.appendChild(
      el('p', 'stat-value', isNum(git.not_pushed) ? signedCount(git.not_pushed, 'коммит', 'коммита', 'коммитов') : 'нет данных')
    );
    cUnpushed.appendChild(el('p', 'stat-note', 'относительно удалённой рабочей ветки'));
    summary.appendChild(cUnpushed);

    container.appendChild(summary);

    const cols = el('div', 'repo-columns');

    // Незакоммиченное по владельцам
    const uncomBox = el('div', 'panel');
    const uncom = git.uncommitted && typeof git.uncommitted === 'object' ? git.uncommitted : {};
    const owners = Object.keys(uncom).sort(function (a, b) {
      return a.localeCompare(b, 'ru');
    });

    uncomBox.appendChild(el('h3', 'section-heading', 'Незакоммиченное по владельцам'));
    if (owners.length === 0) {
      uncomBox.appendChild(el('p', 'calm-empty', 'Незакоммиченных изменений в общей папке нет.'));
    } else {
      const tbl = el('table', 'data-table');
      const thead = el('thead');
      const hr = el('tr');
      hr.appendChild(el('th', '', 'Чьи файлы'));
      hr.appendChild(el('th', '', 'Изменено'));
      hr.appendChild(el('th', '', 'Новых'));
      thead.appendChild(hr);
      tbl.appendChild(thead);

      const tbody = el('tbody');
      for (let i = 0; i < owners.length; i++) {
        const who = owners[i];
        const rec = uncom[who] || {};
        const tr = el('tr');

        const tdWho = el('td', '', who);
        tdWho.setAttribute('data-label', 'Чьи файлы');
        tr.appendChild(tdWho);

        const modVal = isNum(rec.modified) ? signedCount(rec.modified, 'файл', 'файла', 'файлов') : 'нет данных';
        const tdMod = el('td', '', modVal);
        tdMod.setAttribute('data-label', 'Изменено');
        tr.appendChild(tdMod);

        const newVal = isNum(rec.untracked) ? signedCount(rec.untracked, 'файл', 'файла', 'файлов') : 'нет данных';
        const tdNew = el('td', '', newVal);
        tdNew.setAttribute('data-label', 'Новых');
        tr.appendChild(tdNew);

        tbody.appendChild(tr);
      }
      tbl.appendChild(tbody);
      uncomBox.appendChild(tbl);
    }
    cols.appendChild(uncomBox);

    // Последние коммиты
    const commitsBox = el('div', 'panel');
    const commits = Array.isArray(git.last_commits) ? git.last_commits : [];
    commitsBox.appendChild(el('h3', 'section-heading', 'Последние коммиты (' + signedCount(commits.length, 'запись', 'записи', 'записей') + ')'));
    if (commits.length === 0) {
      commitsBox.appendChild(el('p', 'calm-empty', 'Нет данных о последних коммитах.'));
    } else {
      const tbl = el('table', 'data-table');
      const thead = el('thead');
      const hr = el('tr');
      hr.appendChild(el('th', '', 'Дата'));
      hr.appendChild(el('th', '', 'Коммит'));
      hr.appendChild(el('th', '', 'Описание'));
      thead.appendChild(hr);
      tbl.appendChild(thead);

      const tbody = el('tbody');
      for (let i = 0; i < commits.length; i++) {
        const c = commits[i] || {};
        const tr = el('tr');

        const tdDate = el('td', '', c.date ? formatIsoDate(c.date) : 'нет данных');
        tdDate.setAttribute('data-label', 'Дата');
        tdDate.style.whiteSpace = 'nowrap';
        tr.appendChild(tdDate);

        const tdHash = el('td', 'mono', c.hash || 'нет данных');
        tdHash.setAttribute('data-label', 'Коммит');
        tr.appendChild(tdHash);

        const tdSubj = el('td', '');
        tdSubj.setAttribute('data-label', 'Описание');
        tdSubj.appendChild(textOrNoData(c.subject));
        tr.appendChild(tdSubj);

        tbody.appendChild(tr);
      }
      tbl.appendChild(tbody);
      commitsBox.appendChild(tbl);
    }
    cols.appendChild(commitsBox);
    container.appendChild(cols);

    // Почта между чатами
    const mailBox = el('div', 'panel');
    mailBox.appendChild(el('h3', 'section-heading', 'Почта между чатами (' + signedCount(mail.length, 'письмо', 'письма', 'писем') + ')'));
    if (mail.length === 0) {
      mailBox.appendChild(el('p', 'calm-empty', 'Писем в папке почты пока нет.'));
    } else {
      const tbl = el('table', 'data-table');
      const thead = el('thead');
      const hr = el('tr');
      hr.appendChild(el('th', '', 'Дата'));
      hr.appendChild(el('th', '', 'От кого → Кому'));
      hr.appendChild(el('th', '', 'Тема'));
      hr.appendChild(el('th', '', 'Ответ'));
      thead.appendChild(hr);
      tbl.appendChild(thead);

      const tbody = el('tbody');
      for (let i = 0; i < mail.length; i++) {
        const m = mail[i] || {};
        const tr = el('tr');

        const tdDate = el('td', '', m.date || 'нет данных');
        tdDate.setAttribute('data-label', 'Дата');
        tr.appendChild(tdDate);

        const route = (m.from || 'нет данных') + ' → ' + (m.to || 'нет данных');
        const tdRoute = el('td', '', route);
        tdRoute.setAttribute('data-label', 'От кого → Кому');
        tr.appendChild(tdRoute);

        const tdSubj = el('td', '');
        tdSubj.setAttribute('data-label', 'Тема');
        if (m.file) {
          const relKey = 'почта/' + m.file;
          const href = (fileLinks && fileLinks[relKey]) ? fileLinks[relKey] : ('../../Книги/audit-common/почта/' + encodeURIComponent(m.file));
          const a = el('a', 'file-link', m.subject || m.file);
          a.href = href;
          a.target = '_blank';
          a.rel = 'noopener';
          tdSubj.appendChild(a);
        } else {
          tdSubj.appendChild(textOrNoData(m.subject));
        }
        tr.appendChild(tdSubj);

        const tdState = el('td', '');
        tdState.setAttribute('data-label', 'Ответ');
        if (m.needs_reply) {
          tdState.appendChild(makeStateBadge(m.answered ? 'принято' : 'ждёт автора'));
          tdState.lastChild.textContent = m.answered ? 'отвечено' : 'ждёт ответа';
        } else {
          tdState.textContent = 'ответа не требует';
        }
        tr.appendChild(tdState);

        tbody.appendChild(tr);
      }
      tbl.appendChild(tbody);
      mailBox.appendChild(tbl);
    }
    container.appendChild(mailBox);
  }

  // ---------- Экран 7: Другие линии ----------
  function renderLinesScreen(container, st) {
    clearNode(container);

    const lines = Array.isArray(st.lines) ? st.lines : [];

    const header = el('div', 'screen-header');
    header.appendChild(el('h2', 'screen-title', 'Другие линии проекта'));
    header.appendChild(
      el('p', 'screen-lead', 'Сайт, перевод корпуса философии, японская версия, инструмент рассуждения, книги и видео — по мере ведения их записей в общем состоянии.')
    );
    container.appendChild(header);

    if (lines.length === 0) {
      container.appendChild(el('p', 'calm-empty', 'Нет данных о других линиях проекта.'));
      return;
    }

    const grid = el('div', 'lines-grid');
    for (let i = 0; i < lines.length; i++) {
      const l = lines[i] || {};
      const card = el('article', 'dir-card');
      card.setAttribute('data-line-id', l.id || '');

      const top = el('div', 'dir-top');
      top.appendChild(el('h3', 'dir-title', l.title || 'Без названия'));
      top.appendChild(makeStateBadge(l.state));
      card.appendChild(top);

      if (isNum(l.percent)) {
        const pBox = el('div', 'progress-box');
        const track = el('div', 'progress-track');
        const seg = el('div', 'progress-seg-read');
        seg.style.width = Math.max(0, Math.min(100, l.percent)) + '%';
        track.appendChild(seg);
        pBox.appendChild(track);
        pBox.appendChild(el('div', 'progress-legend', 'Ход: ' + l.percent + '%'));
        card.appendChild(pBox);
      }

      const fields = el('div', 'dir-fields');
      appendLabeledValue(fields, 'Сейчас', l.now);
      appendLabeledValue(fields, 'Дальше', l.next);
      appendLabeledValue(fields, 'Ждёт', l.waiting);
      appendLabeledValue(fields, 'Где журнал', stripOuterBackticks(l.journal));
      card.appendChild(fields);

      const footer = el('div', 'dir-footer');
      const upd = el('span', 'dir-updated');
      upd.appendChild(el('span', '', 'Обновлено: '));
      if (l.updated && String(l.updated).trim()) {
        upd.appendChild(document.createTextNode(formatIsoDate(l.updated)));
      } else {
        upd.appendChild(textOrNoData(''));
      }
      footer.appendChild(upd);
      card.appendChild(footer);

      grid.appendChild(card);
    }

    container.appendChild(grid);
  }

  // ---------- Главная функция отрисовки без потери места и ввода ----------
  function renderAll(payload) {
    currentPayload = payload;

    // Сохраняем фокус и прокрутку перед перерисовкой
    const scrollX = window.scrollX;
    const scrollY = window.scrollY;
    const activeEl = document.activeElement;
    const activeId = activeEl && activeEl.id ? activeEl.id : '';
    const selStart = activeEl && typeof activeEl.selectionStart === 'number' ? activeEl.selectionStart : null;
    const selEnd = activeEl && typeof activeEl.selectionEnd === 'number' ? activeEl.selectionEnd : null;

    const genNode = document.getElementById('generated-info');

    if (!payload || typeof payload !== 'object') {
      if (genNode) genNode.textContent = 'Данные собраны: ошибка чтения';
      renderError(
        'Не удалось прочитать данные кабинета',
        'Встроенный блок данных отсутствует или повреждён.'
      );
      return;
    }

    if (payload.ok === false) {
      if (genNode) genNode.textContent = 'Данные собраны: ошибка в status.json';
      renderError(payload.errorTitle, payload.errorMessage, payload.errorDetail);
      return;
    }

    const st = payload.status;
    if (!st || typeof st !== 'object' || !Array.isArray(st.directions)) {
      if (genNode) genNode.textContent = 'Данные собраны: неверный формат status.json';
      renderError(
        'Файл status.json имеет неверный формат',
        'В файле данных отсутствует список направлений (directions) или корневой объект.'
      );
      return;
    }

    // Скрываем панель ошибки
    const errPanel = document.getElementById('error-panel');
    errPanel.hidden = true;
    clearNode(errPanel);

    if (genNode) {
      const collected = payload.collectedAt || st.generated;
      genNode.textContent = collected
        ? ('Данные собраны: ' + formatIsoDate(collected))
        : 'Данные собраны: нет данных';
      if (payload.statusRunWarning) {
        genNode.textContent += ' · новый сбор не удался, показаны прежние данные';
      }
    }

    const briefs = payload.briefs && typeof payload.briefs === 'object' ? payload.briefs : {};
    const fileLinks = payload.fileLinks && typeof payload.fileLinks === 'object' ? payload.fileLinks : {};

    const questions = Array.isArray(st.questions) ? st.questions : [];
    const packages = Array.isArray(st.packages) ? st.packages : [];
    const warnings = Array.isArray(st.warnings) ? st.warnings : [];
    const directions = Array.isArray(st.directions) ? st.directions : [];

    const openQuestionsCount = questions.filter(function (q) { return q && q.status !== 'отвечен'; }).length;
    const waitingPackagesCount = packages.filter(function (p) { return p && p.status === 'сдано'; }).length;

    let decisionsCount = 0;
    for (let i = 0; i < directions.length; i++) {
      if (Array.isArray(directions[i].decisions)) decisionsCount += directions[i].decisions.length;
    }

    setBadge('badge-today', openQuestionsCount + waitingPackagesCount + warnings.length);
    setBadge('badge-directions', directions.length);
    setBadge('badge-questions', openQuestionsCount);
    setBadge('badge-packages', packages.length);
    setBadge('badge-decisions', decisionsCount);

    const todaySec = document.getElementById('screen-today');
    const dirSec = document.getElementById('screen-directions');
    const qSec = document.getElementById('screen-questions');
    const pkgSec = document.getElementById('screen-packages');
    const decSec = document.getElementById('screen-decisions');
    const repoSec = document.getElementById('screen-repo');
    const linesSec = document.getElementById('screen-lines');

    function rerenderQuestionsEverywhere() {
      const sx = window.scrollX;
      const sy = window.scrollY;
      renderTodayScreen(todaySec, st, fileLinks, rerenderQuestionsEverywhere);
      renderQuestionsScreen(qSec, st, fileLinks, rerenderQuestionsEverywhere);
      window.scrollTo(sx, sy);
    }

    renderTodayScreen(todaySec, st, fileLinks, rerenderQuestionsEverywhere);
    renderDirectionsScreen(dirSec, st, briefs);
    renderQuestionsScreen(qSec, st, fileLinks, rerenderQuestionsEverywhere);
    renderPackagesScreen(pkgSec, st);
    renderDecisionsScreen(decSec, st);
    renderRepoScreen(repoSec, st, fileLinks);
    renderLinesScreen(linesSec, st);

    setActiveTab(uiState.activeTab, false);

    // Восстанавливаем фокус и позицию прокрутки
    if (activeId) {
      const restored = document.getElementById(activeId);
      if (restored && typeof restored.focus === 'function') {
        restored.focus({ preventScroll: true });
        if (selStart !== null && selEnd !== null && typeof restored.setSelectionRange === 'function') {
          try {
            restored.setSelectionRange(selStart, selEnd);
          } catch (_) {
            // Для элементов без текстового курсора
          }
        }
      }
    }
    window.scrollTo(scrollX, scrollY);
  }

  // ---------- Автообновление только при открытии с локального сервера ----------
  function startLocalLiveUpdates() {
    if (window.location.protocol !== 'http:' && window.location.protocol !== 'https:') {
      // Открыто двойным щелчком (file://) — никаких сетевых обращений
      return;
    }
    const host = window.location.hostname;
    if (host !== 'localhost' && host !== '127.0.0.1') {
      return;
    }

    const liveInfo = document.getElementById('live-info');
    if (liveInfo) liveInfo.hidden = false;

    function fetchFreshPayload() {
      fetch('/api/payload', { cache: 'no-store' })
        .then(function (res) {
          if (!res.ok) throw new Error('HTTP ' + res.status);
          return res.text();
        })
        .then(function (rawText) {
          if (!rawText || rawText === lastSignature) return;
          const parsed = JSON.parse(rawText);
          lastSignature = rawText;
          renderAll(parsed);
        })
        .catch(function () {
          // Тихо ждём следующего цикла обновления
        });
    }

    if (typeof window.EventSource === 'function') {
      try {
        const es = new window.EventSource('/events');
        es.addEventListener('update', function () {
          fetchFreshPayload();
        });
      } catch (_) {
        // Откат на периодический опрос ниже
      }
    }

    setInterval(fetchFreshPayload, 30000);
  }

  // ---------- Запуск ----------
  function init() {
    loadSavedUiState();
    applyHashIfPresent();

    const buttons = document.querySelectorAll('.tab-btn[data-tab]');
    for (let i = 0; i < buttons.length; i++) {
      buttons[i].addEventListener('click', function () {
        setActiveTab(this.getAttribute('data-tab'), true);
      });
    }

    window.addEventListener('hashchange', function () {
      const before = uiState.activeTab;
      applyHashIfPresent();
      if (uiState.activeTab !== before) {
        setActiveTab(uiState.activeTab, false);
      }
    });

    const dataNode = document.getElementById('cabinet-data');
    if (!dataNode) {
      renderError('Не найден блок данных страницы', 'В HTML-файле отсутствует элемент #cabinet-data.');
      return;
    }

    const rawJson = dataNode.textContent || '';
    lastSignature = rawJson;
    let parsed = null;
    try {
      parsed = JSON.parse(rawJson);
    } catch (err) {
      renderError(
        'Повреждены данные статуса (status.json)',
        'Не удалось разобрать JSON с данными кабинета.',
        err && err.message ? err.message : String(err)
      );
      startLocalLiveUpdates();
      return;
    }

    renderAll(parsed);
    startLocalLiveUpdates();
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    init();
  }
})();
