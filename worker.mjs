import { parentPort, workerData } from 'node:worker_threads';
import v8 from 'node:v8';
import vm from 'node:vm';
import { solveAll } from './solver.mjs';

v8.setFlagsFromString('--expose-gc');
globalThis.__gc = vm.runInNewContext('gc');
parentPort.postMessage(solveAll(workerData));
