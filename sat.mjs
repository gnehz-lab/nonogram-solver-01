// Small deterministic CDCL SAT solver (MiniSat-style): 2-watched literals, 1UIP learning, VSIDS, phase saving,
// Luby restarts, LBD-based clause deletion. Literal l = 2*var + (neg ? 1 : 0). Budget counted in propagations.

export class Sat {
  constructor(nvars) {
    this.n = nvars;
    this.vl = new Uint8Array(2 * nvars); // 0 undef, 1 true, 2 false
    this.level = new Int32Array(nvars);
    this.reason = new Int32Array(nvars).fill(-1);
    this.trail = new Int32Array(nvars + 1); this.tn = 0; this.qh = 0;
    this.lim = []; // trail limits
    this.watches = new Array(2 * nvars);
    for (let i = 0; i < 2 * nvars; i++) this.watches[i] = [];
    this.ca = new Int32Array(1 << 20); this.caN = 0;
    this.act = new Float64Array(nvars); this.inc = 1; this.claInc = 1;
    this.phase = new Uint8Array(nvars); // saved phase: 1 => assign true
    this.seen = new Uint8Array(nvars);
    this.heap = new Int32Array(nvars); this.hpos = new Int32Array(nvars).fill(-1); this.hn = 0;
    this.learnts = []; this.ok = true;
    this.props = 0; this.conflicts = 0; this.limit = Infinity;
    this.tmp = [];
    this.stack = [];
    for (let v = 0; v < nvars; v++) this.heapInsert(v);
    this.fa = null;
  }
  // ---- heap (max by act, ties: smaller var first)
  less(a, b) { const x = this.act[a], y = this.act[b]; return x > y || (x === y && a < b); }
  heapInsert(v) { this.heap[this.hn] = v; this.hpos[v] = this.hn; this.hn++; this.up(this.hn - 1); }
  up(i) {
    const h = this.heap, p = this.hpos, v = h[i];
    while (i > 0) { const pi = (i - 1) >> 1; if (!this.less(v, h[pi])) break; h[i] = h[pi]; p[h[i]] = i; i = pi; }
    h[i] = v; p[v] = i;
  }
  down(i) {
    const h = this.heap, p = this.hpos, v = h[i], n = this.hn;
    for (;;) {
      let c = 2 * i + 1; if (c >= n) break;
      if (c + 1 < n && this.less(h[c + 1], h[c])) c++;
      if (!this.less(h[c], v)) break;
      h[i] = h[c]; p[h[i]] = i; i = c;
    }
    h[i] = v; p[v] = i;
  }
  heapPop() {
    const h = this.heap, v = h[0];
    this.hn--; this.hpos[v] = -1;
    if (this.hn > 0) { h[0] = h[this.hn]; this.hpos[h[0]] = 0; this.down(0); }
    return v;
  }
  bump(v) {
    if ((this.act[v] += this.inc) > 1e100) {
      for (let i = 0; i < this.n; i++) this.act[i] *= 1e-100;
      this.inc *= 1e-100;
    }
    if (this.hpos[v] >= 0) this.up(this.hpos[v]);
  }
  rebuildHeap() { this.hn = 0; this.hpos.fill(-1); for (let v = 0; v < this.n; v++) this.heapInsert(v); }
  // ---- clauses
  alloc(lits, learnt) {
    const need = this.caN + lits.length + 3;
    if (need > this.ca.length) {
      let sz = this.ca.length; while (sz < need) sz *= 2;
      const na = new Int32Array(sz); na.set(this.ca); this.ca = na; this.fa = null;
    }
    const cr = this.caN, ca = this.ca;
    ca[cr] = lits.length; ca[cr + 1] = learnt ? 1 : 0; ca[cr + 2] = 0;
    for (let i = 0; i < lits.length; i++) ca[cr + 3 + i] = lits[i];
    this.caN = need;
    return cr;
  }
  addClause(lits) { // at level 0, before search
    if (!this.ok) return;
    const vl = this.vl;
    const out = [];
    for (const l of lits) {
      if (vl[l] === 1 || out.includes(l ^ 1)) return;
      if (vl[l] === 2 || out.includes(l)) continue;
      out.push(l);
    }
    if (out.length === 0) { this.ok = false; return; }
    if (out.length === 1) { this.enqueue(out[0], -1); if (this.propagate() >= 0) this.ok = false; return; }
    const cr = this.alloc(out, false);
    this.watches[out[0]].push(cr, out[1]);
    this.watches[out[1]].push(cr, out[0]);
  }
  enqueue(l, r) {
    this.vl[l] = 1; this.vl[l ^ 1] = 2;
    const v = l >> 1;
    this.level[v] = this.lim.length; this.reason[v] = r;
    this.trail[this.tn++] = l;
  }
  propagate() {
    const vl = this.vl, ca = this.ca, W = this.watches, trail = this.trail;
    while (this.qh < this.tn) {
      const p = trail[this.qh++], fl = p ^ 1;
      this.props++;
      const ws = W[fl];
      let i = 0, j = 0; const n = ws.length;
      while (i < n) {
        const cr = ws[i], bl = ws[i + 1]; i += 2;
        if (vl[bl] === 1) { ws[j++] = cr; ws[j++] = bl; continue; }
        if (ca[cr + 3] === fl) { ca[cr + 3] = ca[cr + 4]; ca[cr + 4] = fl; }
        const first = ca[cr + 3];
        if (first !== bl && vl[first] === 1) { ws[j++] = cr; ws[j++] = first; continue; }
        const sz = ca[cr], end = cr + 3 + sz;
        let found = false;
        for (let k = cr + 5; k < end; k++) {
          const lk = ca[k];
          if (vl[lk] !== 2) {
            ca[cr + 4] = lk; ca[k] = fl;
            W[lk].push(cr, first);
            found = true; break;
          }
        }
        if (found) continue;
        ws[j++] = cr; ws[j++] = first;
        if (vl[first] === 2) {
          while (i < n) ws[j++] = ws[i++];
          ws.length = j; this.qh = this.tn;
          return cr;
        }
        this.enqueue(first, cr);
      }
      ws.length = j;
    }
    return -1;
  }
  cancelUntil(lv) {
    if (this.lim.length <= lv) return;
    const t = this.lim[lv], vl = this.vl;
    for (let i = this.tn - 1; i >= t; i--) {
      const l = this.trail[i], v = l >> 1;
      vl[l] = 0; vl[l ^ 1] = 0; this.phase[v] = (l & 1) ? 0 : 1;
      this.reason[v] = -1;
      if (this.hpos[v] < 0) this.heapInsert(v);
    }
    this.tn = t; this.qh = t; this.lim.length = lv;
  }
  analyze(confl) {
    const ca = this.ca, seen = this.seen, level = this.level, trail = this.trail;
    const out = this.tmp; out.length = 0; out.push(0);
    let pathC = 0, p = -1, idx = this.tn - 1;
    const cur = this.lim.length;
    do {
      const sz = ca[confl];
      if (ca[confl + 1] & 1) this.claBump(confl);
      for (let k = confl + 3 + (p === -1 ? 0 : 1); k < confl + 3 + sz; k++) {
        const q = ca[k], v = q >> 1;
        if (!seen[v] && level[v] > 0) {
          this.bump(v); seen[v] = 1;
          if (level[v] >= cur) pathC++; else out.push(q);
        }
      }
      while (!seen[trail[idx--] >> 1]);
      p = trail[idx + 1]; confl = this.reason[p >> 1]; seen[p >> 1] = 0; pathC--;
      if (pathC > 0 && confl >= 0 && ca[confl + 3] !== p) { // ensure implied literal first
        const sz2 = ca[confl];
        for (let k = confl + 4; k < confl + 3 + sz2; k++) if (ca[k] === p) { ca[k] = ca[confl + 3]; ca[confl + 3] = p; break; }
      }
    } while (pathC > 0);
    out[0] = p ^ 1;
    // local minimisation
    const toClear = out.slice();
    let j = 1;
    for (let i = 1; i < out.length; i++) {
      const q = out[i], r = this.reason[q >> 1];
      let keep = true;
      if (r >= 0) {
        keep = false;
        const sz = ca[r];
        for (let k = r + 4; k < r + 3 + sz; k++) { const v = ca[k] >> 1; if (!seen[v] && level[v] > 0) { keep = true; break; } }
      }
      if (keep) out[j++] = q;
    }
    out.length = j;
    for (const q of toClear) seen[q >> 1] = 0;
    let bt = 0;
    if (out.length > 1) {
      let mi = 1;
      for (let i = 2; i < out.length; i++) if (level[out[i] >> 1] > level[out[mi] >> 1]) mi = i;
      const t = out[1]; out[1] = out[mi]; out[mi] = t;
      bt = level[out[1] >> 1];
    }
    // lbd
    const lv = new Set(); for (const q of out) lv.add(level[q >> 1]);
    return { bt, lbd: lv.size };
  }
  claBump(cr) { /* activity kept as int counter of recent use */ this.ca[cr + 2] = this.conflicts; }
  reduceDB() {
    const ca = this.ca;
    const L = this.learnts;
    const keep = [];
    const cand = [];
    for (const cr of L) {
      const lbd = ca[cr + 1] >> 2;
      if (lbd <= 2 || ca[cr] <= 2 || this.locked(cr)) keep.push(cr); else cand.push(cr);
    }
    cand.sort((a, b) => (ca[a + 2] - ca[b + 2]) || (a - b)); // least recently used first
    const half = cand.length >> 1;
    for (let i = 0; i < cand.length; i++) { if (i < half) ca[cand[i] + 1] |= 2; else keep.push(cand[i]); }
    this.learnts = keep;
    // purge deleted from watches
    for (let l = 0; l < 2 * this.n; l++) {
      const ws = this.watches[l]; let j = 0;
      for (let i = 0; i < ws.length; i += 2) if (!(ca[ws[i] + 1] & 2)) { ws[j++] = ws[i]; ws[j++] = ws[i + 1]; }
      ws.length = j;
    }
  }
  locked(cr) { const l = this.ca[cr + 3]; return this.vl[l] === 1 && this.reason[l >> 1] === cr; }

  static luby(y, x) {
    let size = 1, seq = 0;
    while (size < x + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
    return Math.pow(y, seq);
  }

  // returns true (sat), false (unsat), null (budget)
  solve() {
    if (!this.ok) return false;
    if (this.propagate() >= 0) return false;
    let restarts = 0, nextReduce = 4000;
    for (;;) {
      const budget = Sat.luby(2, restarts++) * 100;
      let cc = 0;
      for (;;) {
        const confl = this.propagate();
        if (confl >= 0) {
          this.conflicts++; cc++;
          if (this.lim.length === 0) return false;
          const { bt, lbd } = this.analyze(confl);
          this.cancelUntil(bt);
          const out = this.tmp;
          if (out.length === 1) this.enqueue(out[0], -1);
          else {
            const cr = this.alloc(out, true);
            this.ca[cr + 1] = 1 | (lbd << 2); this.ca[cr + 2] = this.conflicts;
            this.watches[out[0]].push(cr, out[1]);
            this.watches[out[1]].push(cr, out[0]);
            this.learnts.push(cr);
            this.enqueue(out[0], cr);
          }
          this.inc /= 0.95;
          if (this.props > this.limit) return null;
        } else {
          if (cc >= budget) { this.cancelUntil(0); break; }
          if (this.conflicts >= nextReduce) { this.reduceDB(); nextReduce = this.conflicts + 4000 + 300 * (this.conflicts / 4000 | 0); }
          let v = -1;
          while (this.hn > 0) { const x = this.heapPop(); if (this.vl[2 * x] === 0) { v = x; break; } }
          if (v < 0) return true;
          this.lim.push(this.tn);
          this.enqueue(2 * v + (this.phase[v] ? 0 : 1), -1);
        }
      }
    }
  }
}
