// Puts the errors of a build log into the annotations of the GitHub check:
// they can be read on the page of the commit without signing in.
// usage: node tools/ci_report.cjs <build.log>
const fs = require('fs');
const lines = fs.readFileSync(process.argv[2], 'utf8').split(/\r?\n/);
const esc = s => s.split('%').join('%25').split('\r').join('%0D').split('\n').join('%0A');
const errs = [];
for (let i = 0; i < lines.length; i++) {
  if (!/^(Error\b|Fatal error|Anomaly)/.test(lines[i])) continue;
  let file = '', line = '';
  for (let k = i; k >= Math.max(0, i - 8); k--) {
    const m = lines[k].match(/^File "\.?\/?([^"]+)", line (\d+)/);
    if (m) { file = m[1]; line = m[2]; break; }
  }
  const body = [];
  for (let k = i; k < Math.min(lines.length, i + 12); k++) {
    if (k > i && /^(File "|make|COQC|ROCQ|Error\b)/.test(lines[k])) break;
    body.push(lines[k]);
  }
  errs.push({ file, line, text: body.join('\n').trim().slice(0, 900) });
}
// files whose own compilation failed, as make names them
const failed = [];
for (const l of lines) {
  const m = l.match(/\*\*\* \[[^\]]*?([^\s\]:]+\.vo)\] (.+)$/);
  if (m && !failed.some(x => x[0] === m[1])) failed.push([m[1], m[2]]);
}
const list = failed.map(x => x[0] + ' (' + x[1] + ')').join('\n');
// GitHub shows at most ten annotations of one step
console.log('::error title=' + failed.length + ' files do not compile::' + esc(list || lines.slice(-25).join('\n')));
for (const e of errs.slice(0, 9)) {
  console.log('::error ' + (e.file ? 'file=' + e.file + ',line=' + e.line + ',' : '') + 'title=Rocq::' + esc((e.file ? e.file + ':' + e.line + '\n' : '') + e.text));
}
if (process.env.GITHUB_STEP_SUMMARY) {
  fs.appendFileSync(process.env.GITHUB_STEP_SUMMARY, '### Files that do not compile: ' + failed.length + '\n\n```\n' + list + '\n\n' +
    errs.map(e => e.file + ':' + e.line + '\n' + e.text).join('\n\n').slice(0, 200000) + '\n```\n');
}
