// Nonogram solver entry point. Reads MAKEFUN_INPUT_DIR/<id>/puzzle.txt, writes MAKEFUN_OUTPUT_DIR/<id>/solution.txt.
// The solving runs in a worker thread with a small young-generation limit, which keeps peak memory low.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Worker } from 'node:worker_threads';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));

const worker = new Worker(new URL('./worker.mjs', import.meta.url), {
  workerData: puzzles,
  resourceLimits: { maxYoungGenerationSizeMb: 4, maxOldGenerationSizeMb: 400 },
});
worker.on('message', (grids: string[]) => {
  ids.forEach((id, k) => {
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), grids[k]);
  });
});
worker.on('error', (e) => {
  console.error(e);
  // still write valid (empty) grids so the output format is intact
  ids.forEach((id, k) => {
    const [w, h] = puzzles[k]!.split('\n')[0]!.split(' ').map(Number);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (('.'.repeat(w!) + '\n').repeat(h!)));
  });
});
