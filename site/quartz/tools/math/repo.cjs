// repo.cjs — чтение репозитория формализации через git: список файлов сборки (_CoqProject) на ветке,
// содержимое файлов, история изменений (с учётом переименований), история карточек, хэш рабочей копии.
// Ничего не пишет в репозиторий.
'use strict';
const { execFileSync } = require('child_process');
const fs = require('fs');
const path = require('path');

const BIG = 1 << 30;

function git(repo, args, opts = {}) {
  return execFileSync('git', ['-C', repo, ...args], { encoding: 'utf8', maxBuffer: BIG, ...opts });
}

function revParse(repo, ref) {
  return git(repo, ['rev-parse', '--verify', `${ref}^{commit}`]).trim();
}

function commitInfo(repo, ref) {
  const [hash, date, subject] = git(repo, ['log', '-1', '--format=%H%x09%cI%x09%s', ref]).trim().split('\t');
  return { hash, date, subject };
}

// _CoqProject на ветке: логические корни (-Q/-R) и список .v.
function coqProject(repo, ref, file = '_CoqProject') {
  const text = git(repo, ['show', `${ref}:${file}`]).replace(/\r/g, '');
  const roots = new Map();
  const files = [];
  for (const raw of text.split('\n')) {
    const line = raw.replace(/#.*$/, '').trim();
    if (!line) continue;
    const m = line.match(/^-(?:Q|R)\s+(\S+)\s+(\S+)/);
    if (m) { roots.set(m[2], m[1].replace(/\/$/, '')); continue; }
    if (/\.v$/.test(line)) files.push(line.replace(/^\.\//, ''));
  }
  return { roots, files: [...new Set(files)] };
}

// path -> blob для всех .v на ветке.
function blobsAt(repo, ref) {
  const out = new Map();
  for (const line of git(repo, ['ls-tree', '-r', '--full-tree', ref]).split('\n')) {
    const m = line.match(/^\d+ blob ([0-9a-f]{40})\t(.+)$/);
    if (m && m[2].endsWith('.v')) out.set(m[2], m[1]);
  }
  return out;
}

// Содержимое объектов: ids -> Map(id -> Buffer). Один процесс git cat-file --batch.
function catBlobs(repo, ids) {
  const uniq = [...new Set(ids)];
  const out = new Map();
  if (!uniq.length) return out;
  const buf = execFileSync('git', ['-C', repo, 'cat-file', '--batch'], { input: uniq.join('\n') + '\n', maxBuffer: BIG });
  let pos = 0;
  while (pos < buf.length) {
    const nl = buf.indexOf(10, pos);
    if (nl < 0) break;
    const head = buf.toString('utf8', pos, nl).split(' ');
    if (head[1] === 'missing') { pos = nl + 1; continue; }
    const size = Number(head[2]);
    out.set(head[0], buf.subarray(nl + 1, nl + 1 + size));
    pos = nl + 1 + size + 1;
  }
  return out;
}

// История .v на ветке: path -> [{commit, date, subject, blob}] от новых к старым.
// Переименования (git -M) склеивают историю: записи старого имени переходят к новому.
// Слияния показываются, только если результат отличается от всех родителей (--cc): правка при
// слиянии — тоже версия, а обычное слияние не дублирует коммиты ветки.
function fileHistory(repo, ref, pathspecs = ['*.v']) {
  const text = git(repo, ['log', '--raw', '--no-abbrev', '-M', '--diff-merges=dense-combined',
    '--format=%x00%H%x09%cI%x09%s', ref, '--', ...pathspecs]);
  const hist = new Map();
  const alias = new Map(); // старое имя -> имя, под которым история собирается
  let cur = null;
  const push = (key, entry) => {
    if (!hist.has(key)) hist.set(key, []);
    const list = hist.get(key);
    if (!list.length || list[list.length - 1].commit !== entry.commit) list.push(entry);
  };
  for (const line of text.split('\n')) {
    if (line.startsWith('\0')) {
      const [commit, date, ...subj] = line.slice(1).split('\t');
      cur = { commit, date, subject: subj.join('\t') };
      continue;
    }
    if (!cur || !line.startsWith(':')) continue;
    const [meta, ...paths] = line.split('\t');
    const k = meta.match(/^:+/)[0].length; // число родителей: 1 — обычный коммит, 2+ — слияние (--cc)
    const parts = meta.slice(k).split(' ');
    const blob = parts[2 * k + 1];
    const status = parts[2 * (k + 1)] || '';
    if (/^0+$/.test(blob || '0')) continue; // файл удалён
    if (k > 1) {
      const p = paths[paths.length - 1];
      push(alias.get(p) || p, { ...cur, blob });
      continue;
    }
    if (status.startsWith('D')) continue;
    if (status.startsWith('R')) {
      const [oldP, newP] = paths;
      const key = alias.get(newP) || newP;
      push(key, { ...cur, blob });
      alias.set(oldP, key);
      continue;
    }
    const p = paths[paths.length - 1];
    push(alias.get(p) || p, { ...cur, blob });
  }
  return hist;
}

// Коммиты, менявшие файлы карточек (по текущей ветке рабочей копии): repoRel -> [{commit, date}].
function pathHistory(repo, rel, ref = 'HEAD') {
  const out = new Map();
  let text;
  try {
    text = git(repo, ['log', '--format=%x00%H%x09%cI', '--name-only', ref, '--', rel]);
  } catch (e) {
    return out;
  }
  let cur = null;
  for (const line of text.split('\n')) {
    if (line.startsWith('\0')) { const [commit, date] = line.slice(1).split('\t'); cur = { commit, date }; continue; }
    const p = line.trim();
    if (!cur || !p) continue;
    if (!out.has(p)) out.set(p, []);
    out.get(p).push(cur);
  }
  return out;
}

// Хэш файла рабочей копии так, как git его запишет (фильтры, autocrlf).
function hashObject(repo, rel) {
  return git(repo, ['hash-object', '--', rel]).trim();
}

// Есть ли blob среди объектов репозитория.
function hasObject(repo, id) {
  try { git(repo, ['cat-file', '-e', `${id}^{blob}`], { stdio: 'ignore' }); return true; } catch (e) { return false; }
}

function walk(dir, out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) walk(p, out);
    else out.push(p);
  }
  return out;
}

module.exports = { git, revParse, commitInfo, coqProject, blobsAt, catBlobs, fileHistory, pathHistory, hashObject, hasObject, walk };
