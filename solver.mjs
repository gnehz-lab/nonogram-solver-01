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


export class Solver {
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
    this.blo = new Int32Array(bl.length); this.bhi = new Int32Array(bl.length); this.rec = false;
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
        if (this.rec) { const q = b0 + i; if (this.blo[q] < 0) this.blo[q] = s; this.bhi[q] = s; }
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

  // feasible start range of every block (blo/bhi) under the current state; call at a propagation fixpoint
  ranges() {
    this.blo.fill(-1); this.rec = true;
    for (let li = 0; li < this.L; li++) this.solveLine(li);
    this.rec = false;
  }

  // probe cell c with value v; returns trail length gained (>=0) or -1 on contradiction. Leaves assignments in place.
  probe(c, v) {
    const m = this.tl;
    this.set(c, v);
    if (!this.propagate()) { this.undo(m); return -1; }
    return this.tl - m;
  }

}

// Attempt configurations. 'it0'/'it1': BP iterations initially / after each decimation round, 'frac': fraction of the
// unknown cells fixed per round, 'stop': stop decimating at this unknown fraction, 'base': unknown fraction at which the
// CNF is built (later decimations become retractable assumptions), 'fp': keep the BP phase (no phase saving).
export const VARIANTS = [
  { it0: 100, it1: 10, frac: 0.05, stop: 0.15, damp: 0.3, base: 0.7, fp: 0 },
  { it0: 200, it1: 20, frac: 0.05, stop: 0.15, damp: 0.3, base: 0.7, fp: 0 },
  { it0: 100, it1: 10, frac: 0.05, stop: 0.3, damp: 0.3, base: 0.9, fp: 0 },
  { it0: 100, it1: 10, frac: 0.02, stop: 0.15, damp: 0.5, base: 0.7, fp: 1 },
];

export class Job {
  constructor(text) {
    this.p = parse(text);
    this.done = false; this.grid = null;
    this.ls = new Solver(this.p);
    const ls = this.ls;
    for (let i = 0; i < ls.L; i++) ls.push(i);
    const ok = ls.propagate();
    this.unknown = ls.N - ls.tl;
    if (ok && this.unknown === 0) { this.done = true; this.grid = ls.cell; }
    this.attempts = 0;
  }
  // BP-guided decimation: repeatedly fix the most confident cells (exact line propagation after each), re-run BP.
  // At v.base unknown fraction a CNF is built; everything decided later is an assumption of the CDCL (see repair).
  // Returns the BP object, or null if nothing usable came out.
  decimate(v, seed) {
    const { p, ls } = this;
    const cells = ls.cell, N = p.w * p.h;
    const bp = new BP(p, cells);
    this.bpIters = 0;
    if (seed) bp.perturb(seed, 0.2);
    bp.run(v.it0, v.damp, v.g || 0, v.rm || 1); this.bpIters += v.it0;
    const un = [];
    this.dec = []; this.decVal = []; this.sat0 = null;
    for (;;) {
      un.length = 0;
      for (let c = 0; c < N; c++) if (!cells[c]) un.push(c);
      if (!this.sat0 && un.length <= v.base * N) { this.sat0 = this.buildFor(bp); this.dec.length = 0; this.decVal.length = 0; }
      if (un.length <= v.stop * N) break;
      un.sort((a, b) => Math.abs(bp.belief[b] - 0.5) - Math.abs(bp.belief[a] - 0.5) || a - b);
      const nb = Math.max(1, Math.floor(v.frac * un.length));
      const m = ls.tl, n0 = this.dec.length;
      let fail = false;
      for (let i = 0; i < nb; i++) {
        const c = un[i];
        if (cells[c]) continue;
        const val = bp.belief[c] > 0.5 ? 1 : 2;
        ls.set(c, val);
        const okp = ls.propagate();
        this.dec.push(c); this.decVal.push(val);
        if (!okp) { fail = true; break; }
      }
      if (fail) { // retry one at a time; a failed literal is flipped
        ls.undo(m); ls.clearQueue(); this.dec.length = n0; this.decVal.length = n0;
        let ok = true;
        for (let i = 0; i < nb && ok; i++) {
          const c = un[i];
          if (cells[c]) continue;
          const m2 = ls.tl; let val = bp.belief[c] > 0.5 ? 1 : 2;
          ls.set(c, val);
          if (!ls.propagate()) { ls.undo(m2); ls.clearQueue(); val = 3 - val; ls.set(c, val); if (!ls.propagate()) ok = false; }
          this.dec.push(c); this.decVal.push(val);
        }
        if (!ok) { // wrong earlier decision: drop this batch and let the CDCL repair the rest
          ls.undo(m); ls.clearQueue(); this.dec.length = n0; this.decVal.length = n0;
          if (!this.sat0) { this.sat0 = this.buildFor(bp); this.dec.length = 0; this.decVal.length = 0; } // wrong decision before the base: build the CNF here
          return bp;
        }
      }
      bp.run(v.it1, v.damp); this.bpIters += v.it1;
    }
    return bp;
  }
  buildFor(bp) { // CNF of the state at the base fraction; the BP phases/activities initialise the CDCL
    const { p, ls } = this, N = p.w * p.h;
    const sat = buildSat(p, ls.cell, ls);
    for (let c = 0; c < N; c++) { sat.phase[c] = bp.belief[c] > 0.5 ? 1 : 0; sat.act[c] = Math.abs(bp.belief[c] - 0.5); }
    sat.rebuildHeap();
    return sat;
  }
  // Assumption-based CDCL on the CNF built at the base state: the later BP decisions are assumptions; whenever the
  // CDCL proves them inconsistent, the latest decision in the unsat core is dropped (learnt clauses are kept).
  // Returns [result(true/false/null), props].
  repair(v, budget) {
    const { p } = this, N = p.w * p.h;
    const sat = this.sat0;
    sat.limit = budget; sat.bcell = N;
    sat.fixedPhase = !!v.fp;
    const A = [];
    for (let i = 0; i < this.dec.length; i++) A.push(2 * this.dec[i] + (this.decVal[i] === 1 ? 0 : 1));
    sat.setAssumptions(A, 60);
    const r = sat.solve();
    const work = sat.props + sat.vis * 0.0238;
    if (r === true) {
      const g = new Uint8Array(N);
      for (let c = 0; c < N; c++) g[c] = sat.vl[2 * c] === 1 ? 1 : 2;
      this.done = true; this.grid = g;
    }
    this.dropped = sat.dropped; this.conf = sat.conflicts;
    return [r, work];
  }
  // one attempt; returns the work spent in propagation-equivalents
  attempt(v, seed, budget) {
    const { ls } = this;
    const mark = ls.tl, w0 = ls.work;
    const bp = this.decimate(v, seed);
    let used = 0;
    if (bp) used = this.repair(v, budget)[1];
    ls.undo(mark); ls.clearQueue();
    this.sat0 = null;
    this.attempts++;
    if (globalThis.__gc) globalThis.__gc();
    return used + 10000 * this.bpIters + 450000 + 76 * (ls.work - w0);
  }
}

export function solveAll(texts, opt = {}) {
  const jobs = texts.map((t) => new Job(t));
  const TOTAL = opt.total ?? 120e6; // deterministic work budget (propagation-equivalents, ~0.25 us each)
  const CAP = opt.cap ?? 45e6;
  let used = 0;
  for (let r = 0; r < 400 && used < TOTAL; r++) {
    for (const j of jobs) {
      if (j.done || used >= TOTAL) continue;
      let b = 6e6;
      if (r > 0) {
        const left = jobs.filter((x) => !x.done).length;
        b = Math.max(8e6, Math.min(CAP, (TOTAL - used) / left / 2));
      }
      used += j.attempt(VARIANTS[r === 0 ? 0 : (r - 1 + (opt.off ?? 0)) % VARIANTS.length], r, Math.min(b, Math.max(1e6, TOTAL - used)));
    }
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
