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
    this.watches = new Array(2 * nvars); this.bin = new Array(2 * nvars); this.bc0 = 0; this.bc1 = 0;
    this.watches.fill(null); this.bin.fill(null);
    this.ca = new Int32Array(1 << 20); this.caN = 0;
    this.act = new Float64Array(nvars); this.inc = 1; this.claInc = 1;
    this.phase = new Uint8Array(nvars); // saved phase: 1 => assign true
    this.seen = new Uint8Array(nvars);
    this.heap = new Int32Array(nvars); this.hpos = new Int32Array(nvars).fill(-1); this.hn = 0;
    this.learnts = []; this.ok = true;
    this.props = 0; this.vis = 0; this.conflicts = 0; this.limit = Infinity; this.maxConf = Infinity;
    this.tmp = []; this.sc = [];
    this.stack = [];
    for (let v = 0; v < nvars; v++) this.heapInsert(v);
    this.fa = null; this.bcell = nvars; this.orig = [];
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
    if (v >= this.bcell) return;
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
  addClause(lits) { // at level 0, before search; lits is only read
    if (!this.ok) return;
    const vl = this.vl, sc = this.sc;
    let m = 0;
    for (let i = 0; i < lits.length; i++) {
      const l = lits[i];
      if (vl[l] === 1) return;
      let dup = false, taut = false;
      for (let j = 0; j < m; j++) { if (sc[j] === l) dup = true; else if (sc[j] === (l ^ 1)) taut = true; }
      if (taut) return;
      if (vl[l] === 2 || dup) continue;
      sc[m++] = l;
    }
    if (m === 0) { this.ok = false; return; }
    if (m === 1) { this.enqueue(sc[0], -1); if (this.propagate() !== -1) this.ok = false; return; }
    if (m === 2) { this.addBin(sc[0], sc[1]); return; }
    const out = sc.slice(0, m);
    const cr = this.alloc(out, false); this.orig.push(cr);
    this.addWatch(out[0], cr, out[1]); this.addWatch(out[1], cr, out[0]);
  }
  addBin(a, b) {
    (this.bin[a] || (this.bin[a] = [])).push(b); (this.bin[b] || (this.bin[b] = [])).push(a);
  }
  addWatch(l, cr, blocker) { (this.watches[l] || (this.watches[l] = [])).push(cr, blocker); }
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
      const bl2 = this.bin[fl];
      if (bl2 !== null) for (let t = 0; t < bl2.length; t++) {
        const o = bl2[t], vo = vl[o];
        if (vo === 1) continue;
        if (vo === 2) { this.bc0 = fl; this.bc1 = o; this.qh = this.tn; return -1000000000; }
        this.enqueue(o, -2 - fl);
      }
      const ws = W[fl];
      if (ws === null) continue;
      let i = 0, j = 0; const n = ws.length; this.vis += n >> 1;
      while (i < n) {
        const cr = ws[i], bl = ws[i + 1]; i += 2;
        if (vl[bl] === 1) { ws[j++] = cr; ws[j++] = bl; continue; }
        if (ca[cr + 3] === fl) { ca[cr + 3] = ca[cr + 4]; ca[cr + 4] = fl; }
        const first = ca[cr + 3];
        if (first !== bl && vl[first] === 1) { ws[j++] = cr; ws[j++] = first; continue; }
        const sz = ca[cr], end = cr + 3 + sz;
        let found = false;
        let k = cr + 5;
        for (; k < end; k++) {
          const lk = ca[k];
          if (vl[lk] !== 2) {
            ca[cr + 4] = lk; ca[k] = fl;
            (W[lk] || (W[lk] = [])).push(cr, first);
            found = true; break;
          }
        }
        this.vis += k - cr - 5;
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
      vl[l] = 0; vl[l ^ 1] = 0; if (!this.fixedPhase) this.phase[v] = (l & 1) ? 0 : 1;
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
      if (confl >= 0) {
        const sz = ca[confl]; this.vis += sz;
        if (ca[confl + 1] & 1) this.claBump(confl);
        for (let k = confl + 3 + (p === -1 ? 0 : 1); k < confl + 3 + sz; k++) {
          const q = ca[k], v = q >> 1;
          if (!seen[v] && level[v] > 0) {
            this.bump(v); seen[v] = 1;
            if (level[v] >= cur) pathC++; else out.push(q);
          }
        }
      } else if (confl === -1000000000) {
        for (let t = 0; t < 2; t++) {
          const q = t === 0 ? this.bc0 : this.bc1, v = q >> 1;
          if (!seen[v] && level[v] > 0) {
            this.bump(v); seen[v] = 1;
            if (level[v] >= cur) pathC++; else out.push(q);
          }
        }
      } else { // binary reason: the other (false) literal
        const q = -2 - confl, v = q >> 1;
        if (!seen[v] && level[v] > 0) {
          this.bump(v); seen[v] = 1;
          if (level[v] >= cur) pathC++; else out.push(q);
        }
      }
      while (!seen[trail[idx--] >> 1]);
      p = trail[idx + 1]; confl = this.reason[p >> 1]; seen[p >> 1] = 0; pathC--;
    } while (pathC > 0);
    out[0] = p ^ 1;
    // recursive minimisation
    const toClear = out.slice();
    let j = 1;
    let abs = 0; for (let i = 1; i < out.length; i++) abs |= 1 << (level[out[i] >> 1] & 31);
    for (let i = 1; i < out.length; i++) {
      const q = out[i];
      if (this.reason[q >> 1] === -1 || !this.litRedundant(q, abs, toClear)) out[j++] = q;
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
      const ws = this.watches[l]; if (ws === null) continue; let j = 0;
      for (let i = 0; i < ws.length; i += 2) if (!(ca[ws[i] + 1] & 2)) { ws[j++] = ws[i]; ws[j++] = ws[i + 1]; }
      ws.length = j;
    }
  }
  // garbage-collect the clause arena (call at decision level 0 right after reduceDB)
  compact() {
    const old = this.ca, live = this.orig.length + this.learnts.length;
    let size = 0;
    for (const cr of this.orig) size += old[cr] + 3;
    for (const cr of this.learnts) size += old[cr] + 3;
    const ca = new Int32Array(Math.max(1 << 20, size * 2));
    let n = 0;
    const move = (cr) => { const m = old[cr] + 3; ca.set(old.subarray(cr, cr + m), n); const r = n; n += m; return r; };
    this.orig = this.orig.map(move);
    this.learnts = this.learnts.map(move);
    this.ca = ca; this.caN = n; this.fa = null;
    for (let l = 0; l < 2 * this.n; l++) { const ws = this.watches[l]; if (ws !== null) ws.length = 0; }
    const rw = (cr) => { this.addWatch(ca[cr + 3], cr, ca[cr + 4]); this.addWatch(ca[cr + 4], cr, ca[cr + 3]); };
    for (const cr of this.orig) rw(cr);
    for (const cr of this.learnts) rw(cr);
    for (let i = 0; i < this.tn; i++) this.reason[this.trail[i] >> 1] = -1;
  }
  locked(cr) { const l = this.ca[cr + 3]; return this.vl[l] === 1 && this.reason[l >> 1] === cr; }

  // a (assumption literal) is false: collect the assumption literals responsible into this.core
  analyzeFinal(a) {
    const core = this.core = [a];
    if (this.lim.length === 0) return;
    const seen = this.seen, level = this.level, ca = this.ca, trail = this.trail;
    seen[a >> 1] = 1;
    const touched = [a >> 1];
    for (let i = this.tn - 1; i >= this.lim[0]; i--) {
      const x = trail[i] >> 1;
      if (!seen[x]) continue;
      const r = this.reason[x];
      if (r === -1) { if (level[x] > 0) core.push(trail[i]); }
      else if (r <= -2) { const v = (-2 - r) >> 1; if (level[v] > 0 && !seen[v]) { seen[v] = 1; touched.push(v); } }
      else { for (let k = r + 4; k < r + 3 + ca[r]; k++) { const v = ca[k] >> 1; if (level[v] > 0 && !seen[v]) { seen[v] = 1; touched.push(v); } } }
    }
    for (const v of touched) seen[v] = 0;
    this.seen.fill(0);
  }

  coreFromConflict(confl) {
    const core = this.core = [];
    const seen = this.seen, level = this.level, ca = this.ca, trail = this.trail;
    const touched = [];
    const mark = (q) => { const v = q >> 1; if (level[v] > 0 && !seen[v]) { seen[v] = 1; touched.push(v); } };
    if (confl === -1000000000) { mark(this.bc0); mark(this.bc1); }
    else for (let k = confl + 3; k < confl + 3 + ca[confl]; k++) mark(ca[k]);
    for (let i = this.tn - 1; i >= this.lim[0]; i--) {
      const x = trail[i] >> 1;
      if (!seen[x]) continue;
      const r = this.reason[x];
      if (r === -1) core.push(trail[i]);
      else if (r <= -2) mark(-2 - r);
      else for (let k = r + 4; k < r + 3 + ca[r]; k++) mark(ca[k]);
    }
    for (const v of touched) seen[v] = 0;
  }
  litRedundant(p, abs, toClear) {
    const seen = this.seen, level = this.level, reason = this.reason, ca = this.ca, st = this.rstack || (this.rstack = []);
    st.length = 0; st.push(p);
    const top = toClear.length;
    while (st.length > 0) {
      const q = st.pop(), r = reason[q >> 1];
      const lo = r >= 0 ? r + 4 : 0, hi = r >= 0 ? r + 3 + ca[r] : 1; this.vis += hi - lo;
      for (let k = lo; k < hi; k++) {
        const l = r >= 0 ? ca[k] : -2 - r, v = l >> 1;
        if (seen[v] || level[v] === 0) continue;
        if (reason[v] !== -1 && ((1 << (level[v] & 31)) & abs) !== 0) { seen[v] = 1; st.push(l); toClear.push(l); }
        else {
          for (let t = top; t < toClear.length; t++) seen[toClear[t] >> 1] = 0;
          toClear.length = top; return false;
        }
      }
    }
    return true;
  }
  static luby(y, x) {
    let size = 1, seq = 0;
    while (size < x + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
    return Math.pow(y, seq);
  }

  // returns true (sat), false (unsat), null (budget)
  // assumps: array of literals decided first (levels 1..n); on false, this.core lists the assumption literals involved
  // Assumptions: literals decided first, in groups of `gs` per decision level (level g+1 = group g). A conflict among
  // assumption levels is not analysed: the latest assumption in its unsat core is dropped and the groups from there
  // on are re-asserted (learnt clauses stay valid, they never depend on the assumptions being true).
  setAssumptions(lits, groups) {
    this.asm = lits;
    this.aidx = new Int32Array(this.n).fill(-1);
    for (let i = 0; i < lits.length; i++) this.aidx[lits[i] >> 1] = i;
    this.arem = new Uint8Array(lits.length);
    this.gs = Math.max(1, Math.ceil(lits.length / groups));
    this.ng = Math.ceil(lits.length / this.gs);
    this.dropped = 0;
  }
  dropCulprit() { // core in this.core (assumption literals); returns false if no assumption is responsible
    let cu = -1;
    for (const l of this.core) { const i = this.aidx[l >> 1]; if (i > cu) cu = i; }
    if (cu < 0) return false;
    this.arem[cu] = 1; this.dropped++;
    this.cancelUntil(Math.floor(cu / this.gs));
    return true;
  }

  // returns true (sat), false (unsat), null (budget)
  solve() {
    this.core = [];
    if (!this.ok) return false;
    if (this.propagate() !== -1) return false;
    const A = this.asm, ng = A ? this.ng : 0, gs = this.gs, arem = this.arem, vl = this.vl;
    let restarts = 0, nextReduce = 4000;
    for (;;) {
      const budget = Sat.luby(2, restarts++) * (this.restartUnit || 100);
      let cc = 0;
      for (;;) {
        const confl = this.propagate();
        if (confl !== -1) {
          this.conflicts++; cc++;
          if (this.lim.length === 0) return false;
          if (this.lim.length <= ng) {
            this.coreFromConflict(confl);
            if (!this.dropCulprit()) return false;
            if (this.props + this.vis * 0.0238 > this.limit) return null;
            continue;
          }
          const { bt, lbd } = this.analyze(confl);
          this.cancelUntil(bt);
          const out = this.tmp;
          if (out.length === 1) this.enqueue(out[0], -1);
          else if (out.length === 2) { this.addBin(out[0], out[1]); this.enqueue(out[0], -2 - out[1]); }
          else {
            const cr = this.alloc(out, true);
            this.ca[cr + 1] = 1 | (lbd << 2); this.ca[cr + 2] = this.conflicts;
            this.addWatch(out[0], cr, out[1]); this.addWatch(out[1], cr, out[0]);
            this.learnts.push(cr);
            this.enqueue(out[0], cr);
          }
          this.inc /= (this.decay || 0.95);
          if (this.props + this.vis * 0.0238 > this.limit || this.conflicts >= this.maxConf) return null;
        } else {
          if (cc >= budget) { this.cancelUntil(Math.min(ng, this.lim.length)); break; }
          if (this.conflicts >= nextReduce) { this.cancelUntil(0); this.reduceDB(); this.compact(); nextReduce = this.conflicts + 4000 + 300 * (this.conflicts / 4000 | 0); }
          if (this.lim.length < ng) { // assert the next assumption group
            const g = this.lim.length;
            this.lim.push(this.tn);
            const e = Math.min(A.length, (g + 1) * gs);
            for (let i = g * gs; i < e; i++) {
              if (arem[i]) continue;
              const a = A[i];
              if (vl[a] === 1) continue;
              if (vl[a] === 2) { this.analyzeFinal(a); if (!this.dropCulprit()) return false; break; }
              this.enqueue(a, -1);
            }
            continue;
          }
          let v = -1;
          while (this.hn > 0) { const x = this.heapPop(); if (vl[2 * x] === 0) { v = x; break; } }
          if (v < 0) return true;
          this.lim.push(this.tn);
          this.enqueue(2 * v + (this.phase[v] ? 0 : 1), -1);
        }
      }
    }
  }
}
