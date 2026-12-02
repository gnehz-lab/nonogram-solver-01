// Belief propagation over line factors (each line = exact sum-product DP). Estimates P(cell filled).
const EPS = 1e-3;

function pre(w1, w0, n, b, k, out, C, cp) {
  const W = n + 1;
  let acc = 1;
  for (let s = 0; s <= n; s++) { cp[s] = acc; if (s < n) acc *= w0[s]; }
  for (let i = 0; i < k; i++) {
    const bi = b[i], o = i * W;
    for (let s = 0; s <= n; s++) out[o + s] = s + bi <= n ? cp[s] : 0;
    if (i === k - 1) break;
    C[0] = 0;
    for (let t = 1; t <= n; t++) {
      let c = C[t - 1] * w0[t - 1];
      const s = t - bi;
      if (s >= 0) {
        let wp = out[o + s];
        if (wp !== 0) { for (let u = s; u < t; u++) wp *= w1[u]; c += wp; }
      }
      C[t] = c;
    }
    cp[0] = 0;
    for (let s = 1; s <= n; s++) cp[s] = C[s - 1] * w0[s - 1];
  }
}

export class BP {
  constructor(p, cells) {
    const { w, h } = p;
    this.p = p; this.w = w; this.h = h; this.cells = cells;
    const M = Math.max(w, h) + 2;
    let K = 1; for (const c of [...p.rows, ...p.cols]) K = Math.max(K, c.length);
    this.A = new Float64Array((K + 1) * M); this.Bm = new Float64Array((K + 1) * M);
    this.C = new Float64Array(M); this.cp = new Float64Array(M);
    this.w1 = new Float64Array(M); this.w0 = new Float64Array(M); this.r1 = new Float64Array(M); this.r0 = new Float64Array(M);
    this.diff = new Float64Array(M + 1); this.q = new Float64Array(M);
    this.br = new Array(K);
    const N = w * h;
    this.msgR = new Float64Array(N).fill(0.5); this.msgC = new Float64Array(N).fill(0.5);
    this.seed = 0;
    this.belief = new Float64Array(N); this.logR = new Float64Array(N);
  }
  perturb(seed, amp) {
    let x = (seed * 2654435761 + 12345) >>> 0;
    const rnd = () => { x = (Math.imul(x, 1664525) + 1013904223) >>> 0; return x / 4294967296; };
    for (let c = 0; c < this.msgR.length; c++) { this.msgR[c] = 0.5 + amp * (rnd() - 0.5); this.msgC[c] = 0.5 + amp * (rnd() - 0.5); }
  }
  // compute P(filled) for a line given priors pin[j] (prob filled from other factor) and fixed[j]; out: this.q
  line(pin, fixed, n, b) {
    const k = b.length, w1 = this.w1, w0 = this.w0, q = this.q, W = n + 1;
    for (let j = 0; j < n; j++) {
      const f = fixed[j];
      if (f === 1) { w1[j] = 1; w0[j] = 0; } else if (f === 2) { w1[j] = 0; w0[j] = 1; } else { w1[j] = pin[j]; w0[j] = 1 - pin[j]; }
    }
    if (k === 0) { for (let j = 0; j < n; j++) q[j] = 0; return true; }
    const r1 = this.r1, r0 = this.r0;
    for (let j = 0; j < n; j++) { r1[j] = w1[n - 1 - j]; r0[j] = w0[n - 1 - j]; }
    const br = this.br; for (let i = 0; i < k; i++) br[i] = b[k - 1 - i];
    pre(w1, w0, n, b, k, this.A, this.C, this.cp);
    pre(r1, r0, n, br, k, this.Bm, this.C, this.cp);
    const D = this.diff; for (let j = 0; j <= n; j++) D[j] = 0;
    let Z = 0;
    for (let i = 0; i < k; i++) {
      const bi = b[i], o = i * W, ro = (k - 1 - i) * W;
      for (let s = 0; s + bi <= n; s++) {
        const a = this.A[o + s]; if (a === 0) continue;
        const bb = this.Bm[ro + n - s - bi]; if (bb === 0) continue;
        let m = a * bb;
        for (let u = s; u < s + bi; u++) m *= w1[u];
        if (m === 0) continue;
        if (i === 0) Z += m;
        D[s] += m; D[s + bi] -= m;
      }
    }
    if (!(Z > 0)) return false;
    let run = 0;
    for (let j = 0; j < n; j++) { run += D[j]; let v = run / Z; q[j] = v < 0 ? 0 : v > 1 ? 1 : v; }
    return true;
  }
  sweep(damp) {
    const { w, h, p, cells } = this;
    const pin = new Float64Array(Math.max(w, h)), fx = new Uint8Array(Math.max(w, h));
    let bad = 0;
    for (let phase = 0; phase < 2; phase++) {
      const nl = phase === 0 ? h : w, n = phase === 0 ? w : h;
      const src = phase === 0 ? this.msgC : this.msgR, dst = phase === 0 ? this.msgR : this.msgC;
      for (let l = 0; l < nl; l++) {
        const st = phase === 0 ? 1 : w, base = phase === 0 ? l * w : l;
        for (let j = 0; j < n; j++) {
          const c = base + j * st; fx[j] = cells[c];
          let x = src[c];
          const lr = this.logR[c];
          if (lr !== 0) { const o = (x / (1 - x)) * Math.exp(lr); x = o / (1 + o); }
          pin[j] = x < EPS ? EPS : x > 1 - EPS ? 1 - EPS : x;
        }
        if (!this.line(pin, fx, n, phase === 0 ? p.rows[l] : p.cols[l])) { bad++; continue; }
        for (let j = 0; j < n; j++) {
          const c = base + j * st;
          if (fx[j]) continue;
          let qq = this.q[j]; qq = qq < 1e-9 ? 1e-9 : qq > 1 - 1e-9 ? 1 - 1e-9 : qq;
          const o = (qq / (1 - qq)) / (pin[j] / (1 - pin[j]));
          let m = o / (1 + o);
          m = m < EPS ? EPS : m > 1 - EPS ? 1 - EPS : m;
          dst[c] = damp * dst[c] + (1 - damp) * m;
        }
      }
    }
    return bad;
  }
  run(iters, damp = 0.3, gamma = 0, rmax = 1) {
    let bad = 0;
    for (let i = 0; i < iters; i++) {
      bad = this.sweep(damp);
      if (gamma > 0) {
        this.finish();
        const rho = rmax * (1 - Math.pow(i + 1, -gamma));
        for (let c = 0; c < this.N; c++) {
          if (this.cells[c]) continue;
          let b = this.belief[c]; b = b < 1e-6 ? 1e-6 : b > 1 - 1e-6 ? 1 - 1e-6 : b;
          this.logR[c] = rho * Math.log(b / (1 - b));
        }
      }
    }
    this.finish();
    return bad;
  }
  finish() {
    const N = this.N = this.w * this.h, cells = this.cells, bel = this.belief;
    for (let c = 0; c < N; c++) {
      if (cells[c] === 1) bel[c] = 1; else if (cells[c] === 2) bel[c] = 0;
      else {
        const o = (this.msgR[c] / (1 - this.msgR[c])) * (this.msgC[c] / (1 - this.msgC[c]));
        bel[c] = o / (1 + o);
      }
    }
  }
}
