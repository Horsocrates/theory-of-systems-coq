import path from 'node:path';
import { buildCabinet } from './src/builder.mjs';

function parseArgs(argv) {
  const opts = {
    skipStatusScript: process.env.CABINET_SKIP_STATUS === '1'
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--no-status') {
      opts.skipStatusScript = true;
    } else if (arg === '--status-json' && argv[i + 1]) {
      opts.statusJsonPath = path.resolve(argv[++i]);
    } else if (arg === '--out' && argv[i + 1]) {
      opts.outHtmlPath = path.resolve(argv[++i]);
    } else if (arg === '--repo' && argv[i + 1]) {
      opts.repoDir = path.resolve(argv[++i]);
    }
  }
  return opts;
}

const opts = parseArgs(process.argv.slice(2));
const result = buildCabinet(opts);

if (result.ok) {
  const st = result.payload.status;
  const dirs = Array.isArray(st.directions) ? st.directions.length : 0;
  const openQ = Array.isArray(st.questions)
    ? st.questions.filter((q) => q && q.status !== 'отвечен').length
    : 0;
  console.log(
    `Кабинет собран: ${result.outHtmlPath} (направлений: ${dirs}, открытых вопросов: ${openQ})`
  );
} else {
  console.warn(
    `Кабинет записан со страницей ошибки (${result.payload.errorDetail}): ${result.outHtmlPath}`
  );
}
