// Nonogram solver: exact line solving (DP) + propagation, failed-literal probing, DFS with trail undo,
// deterministic work-counter budgets and restarts. No clock, no randomness.

import { buildSat } from './encode.mjs';
import { BP } from './bp.mjs';

export function parse(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => { const a = s.trim().split(/\s+/).map(Number); return a.length === 1 && a[0] === 0 ? [] : a; };
  const rows = [], cols = [];
  for (let i = 0; i < h; i++) rows.push(clue(lines[1 + i]));
  for (let i = 0; i < w; i++) cols.push(clue(lines[1 + h + i]));
  return { w, h, rows, cols };
}


class Solver {
  constructor(p) {
    const { w, h } = p;
    this.w = w; this.h = h;
    const L = h + w;
    this.L = L;
    this.base = new Int32Array(L); this.stride = new Int32Array(L); this.len = new Int32Array(L);
    this.coff = new Int32Array(L + 1);
    const bl = [];
    for (let i = 0; i < L; i++) {
      const c = i < h ? p.rows[i] : p.cols[i - h];
      if (i < h) { this.base[i] = i * w; this.stride[i] = 1; this.len[i] = w; }
      else { this.base[i] = i - h; this.stride[i] = w; this.len[i] = h; }
      this.coff[i] = bl.length;
      for (const b of c) bl.push(b);
    }
    this.coff[L] = bl.length;
    this.B = Int32Array.from(bl);
    const N = w * h;
    this.N = N;
    this.cell = new Uint8Array(N); // 0 unk, 1 filled, 2 empty
    this.unk = new Int32Array(L);
    for (let i = 0; i < L; i++) this.unk[i] = this.len[i];
    this.trail = new Int32Array(N + 1); this.tl = 0;
    this.queue = new Int32Array(L + 1); this.inq = new Uint8Array(L); this.qh = 0; this.qn = 0; this.qc = 0;
    const M = Math.max(w, h) + 2, K = Math.max(...[...p.rows, ...p.cols].map((c) => c.length)) + 2;
    this.f = new Uint8Array(K * M); this.g = new Uint8Array(K * M);
    this.Lc = new Uint8Array(M); this.pf = new Int32Array(M); this.pe = new Int32Array(M);
    this.D = new Int32Array(M); this.can0 = new Uint8Array(M); this.can1 = new Uint8Array(M);
    this.work = 0;
    this.M = M;
    // line state hash-free; contradiction flag
  }

  set(c, v) {
    this.cell[c] = v;
    this.trail[this.tl++] = c;
    const w = this.w;
    this.unk[(c / w) | 0]--; this.unk[this.h + (c % w)]--;
    this.push((c / w) | 0); this.push(this.h + (c % w));
  }
  push(li) {
    if (this.inq[li]) return;
    this.inq[li] = 1;
    this.queue[this.qn] = li; this.qn = this.qn === this.L ? 0 : this.qn + 1; this.qc++;
  }
  undo(mark) {
    const w = this.w, h = this.h;
    while (this.tl > mark) {
      const c = this.trail[--this.tl];
      this.cell[c] = 0;
      this.unk[(c / w) | 0]++; this.unk[h + (c % w)]++;
    }
  }
  clearQueue() {
    while (this.qc > 0) { this.inq[this.queue[this.qh]] = 0; this.qh = this.qh === this.L ? 0 : this.qh + 1; this.qc--; }
  }

  // propagate until fixpoint; returns false on contradiction
  propagate() {
    const q = this.queue, L = this.L;
    while (this.qc > 0) {
      const li = q[this.qh];
      this.qh = this.qh === L ? 0 : this.qh + 1; this.qc--;
      this.inq[li] = 0;
      if (!this.solveLine(li)) { this.clearQueue(); return false; }
    }
    return true;
  }

  solveLine(li) {
    this.work++;
    const n = this.len[li], base = this.base[li], st = this.stride[li];
    const b0 = this.coff[li], k = this.coff[li + 1] - b0, B = this.B;
    const cell = this.cell, Lc = this.Lc, pf = this.pf, pe = this.pe, f = this.f, g = this.g;
    const W = n + 1;
    pf[0] = 0; pe[0] = 0;
    for (let j = 0; j < n; j++) {
      const v = cell[base + j * st];
      Lc[j] = v;
      pf[j + 1] = pf[j] + (v === 1 ? 1 : 0);
      pe[j + 1] = pe[j] + (v === 2 ? 1 : 0);
    }
    for (let j = 0; j <= n; j++) f[j] = pf[j] === 0 ? 1 : 0;
    for (let i = 1; i <= k; i++) {
      const b = B[b0 + i - 1], o = i * W, po = (i - 1) * W;
      for (let j = 0; j <= n; j++) {
        let v = 0;
        if (j > 0 && Lc[j - 1] !== 1 && f[o + j - 1]) v = 1;
        else if (j >= b) {
          const s = j - b;
          if (pe[j] === pe[s]) {
            if (i === 1) v = f[s];
            else if (s >= 1 && Lc[s - 1] !== 1 && f[po + s - 1]) v = 1;
          }
        }
        f[o + j] = v;
      }
    }
    if (!f[k * W + n]) return false;
    const ko = k * W;
    for (let j = 0; j <= n; j++) g[ko + j] = pf[n] - pf[j] === 0 ? 1 : 0;
    for (let i = k - 1; i >= 0; i--) {
      const b = B[b0 + i], o = i * W, no = (i + 1) * W;
      for (let j = n; j >= 0; j--) {
        let v = 0;
        if (j < n && Lc[j] !== 1 && g[o + j + 1]) v = 1;
        else if (j + b <= n) {
          const e = j + b;
          if (pe[e] === pe[j]) {
            if (i === k - 1) v = g[no + e];
            else if (e < n && Lc[e] !== 1 && g[no + e + 1]) v = 1;
          }
        }
        g[o + j] = v;
      }
    }
    const D = this.D, can0 = this.can0;
    for (let j = 0; j <= n; j++) D[j] = 0;
    for (let i = 0; i < k; i++) {
      const b = B[b0 + i], o = i * W, no = (i + 1) * W;
      const last = i === k - 1;
      for (let s = 0; s + b <= n; s++) {
        const e = s + b;
        if (pe[e] !== pe[s]) continue;
        if (i === 0) { if (!f[s]) continue; }
        else if (!(s >= 1 && Lc[s - 1] !== 1 && f[o + s - 1])) continue;
        if (last) { if (!g[ko + e]) continue; }
        else if (!(e < n && Lc[e] !== 1 && g[no + e + 1])) continue;
        D[s]++; D[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < n; c++) {
      run += D[c];
      const v = Lc[c];
      if (v !== 0) continue;
      let e = 0;
      for (let i = 0; i <= k; i++) if (f[i * W + c] && g[i * W + c + 1]) { e = 1; break; }
      if (run > 0) {
        if (!e) this.set(base + c * st, 1);
      } else {
        // run==0 -> cannot be filled
        this.set(base + c * st, 2);
      }
    }
    return true;
  }

  // probe cell c with value v; returns trail length gained (>=0) or -1 on contradiction. Leaves assignments in place.
  probe(c, v) {
    const m = this.tl;
    this.set(c, v);
    if (!this.propagate()) { this.undo(m); return -1; }
    return this.tl - m;
  }

}

// variants of the BP guidance, tried in turn
const VARIANTS = [
  { iters: 30, damp: 0.3, scale: 1 },
  { iters: 60, damp: 0.5, scale: 10 },
  { iters: 40, damp: 0.7, scale: 3 },
  { iters: 80, damp: 0.3, scale: 30 },
  { iters: 50, damp: 0.6, scale: 1 },
  { iters: 25, damp: 0.0, scale: 100 },
];

function checkModel(p, g) { return true; }

class Job {
  constructor(text) {
    this.p = parse(text);
    this.done = false; this.grid = null;
    const ls = new Solver(this.p);
    for (let i = 0; i < ls.L; i++) ls.push(i);
    const ok = ls.propagate();
    this.cells = ls.cell;
    this.unknown = 0;
    for (let c = 0; c < ls.N; c++) if (!this.cells[c]) this.unknown++;
    if (ok && this.unknown === 0) { this.done = true; this.grid = this.cells; }
    this.attempts = 0; this.props = 0;
  }
  attempt(variant, budget) {
    const v = VARIANTS[variant % VARIANTS.length];
    const { p, cells } = this;
    const N = p.w * p.h;
    const bp = new BP(p, cells);
    bp.run(v.iters, v.damp);
    const sat = buildSat(p, cells);
    for (let c = 0; c < N; c++) {
      sat.phase[c] = bp.belief[c] > 0.5 ? 1 : 0;
      sat.act[c] = Math.abs(bp.belief[c] - 0.5) * v.scale;
    }
    sat.rebuildHeap();
    sat.limit = budget;
    const r = sat.solve();
    this.props += sat.props;
    this.attempts++;
    if (r === true) {
      const g = new Uint8Array(N);
      for (let c = 0; c < N; c++) g[c] = sat.vl[2 * c] === 1 ? 1 : 2;
      this.done = true; this.grid = g;
    }
    return sat.props;
  }
}

export function solveAll(texts) {
  const jobs = texts.map((t) => new Job(t));
  const TOTAL = +(process.env.NGTOTAL || 110e6);
  let used = 0;
  for (let round = 0; round < 12 && used < TOTAL; round++) {
    const budget = 4e6 * Math.pow(2, round >> 1);
    for (const j of jobs) {
      if (j.done || used >= TOTAL) continue;
      used += j.attempt(round, budget);
    }
    if (process.env.NGDBG) console.error('round', round, 'used', used, 'unsolved', jobs.filter((j) => !j.done).length);
  }
  return jobs.map(render);
}

function render(j) {
  const { w, h } = j.p;
  const rows = [];
  for (let r = 0; r < h; r++) {
    let line = '';
    for (let c = 0; c < w; c++) line += j.grid && j.grid[r * w + c] === 1 ? '#' : '.';
    rows.push(line);
  }
  return rows.join('\n') + '\n';
}
