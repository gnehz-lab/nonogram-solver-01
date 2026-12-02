// CNF encoding of a nonogram. Vars 0..w*h-1 are cells (true = filled). For every block, order variables
// X(i,s) = "start_i >= s" and cover variables Y(i,c) = "block i covers cell c".
import { Sat } from './sat.mjs';

const TRUE = -1, FALSE = -2;
const NOY = true;

export function buildSat(p, cells) {
  const { w, h } = p;
  const lines = [];
  for (let r = 0; r < h; r++) lines.push({ clue: p.rows[r], n: w, cell: (j) => r * w + j });
  for (let c = 0; c < w; c++) lines.push({ clue: p.cols[c], n: h, cell: (j) => j * w + c });
  // first pass: count variables
  let nv = w * h;
  const plan = lines.map((ln) => {
    const k = ln.clue.length, n = ln.n, b = ln.clue;
    const lo = new Array(k), hi = new Array(k), xb = new Array(k), yb = new Array(k), sb = new Array(k);
    let pre = 0; const suf = new Array(k + 1).fill(0);
    for (let i = k - 1; i >= 0; i--) suf[i] = suf[i + 1] + b[i];
    for (let i = 0; i < k; i++) {
      lo[i] = pre; pre += b[i] + 1;
      hi[i] = n - suf[i] - (k - 1 - i);
      xb[i] = nv; nv += Math.max(0, hi[i] - lo[i]); // X(i,s) for s in lo+1..hi
      yb[i] = nv; if (!NOY) nv += hi[i] + b[i] - lo[i]; // Y(i,c) for c in lo..hi+b-1
      sb[i] = nv; nv += hi[i] - lo[i] + 1; // S(i,s): start == s
    }
    return { lo, hi, xb, yb, sb };
  });
  const sat = new Sat(nv);
  lines.forEach((ln, li) => {
    const { lo, hi, xb, yb, sb } = plan[li];
    const k = ln.clue.length, n = ln.n, b = ln.clue;
    const X = (i, s) => (s <= lo[i] ? TRUE : s > hi[i] ? FALSE : 2 * (xb[i] + s - lo[i] - 1));
    const neg = (l) => (l === TRUE ? FALSE : l === FALSE ? TRUE : l ^ 1);
    const add = (...ls) => {
      const out = [];
      for (const l of ls) { if (l === TRUE) return; if (l !== FALSE) out.push(l); }
      sat.addClause(out);
    };
    const USE_S = true;
    const cover = new Array(n); for (let j = 0; j < n; j++) cover[j] = [];
    for (let i = 0; i < k; i++) {
      for (let s = lo[i]; s < hi[i]; s++) add(neg(X(i, s + 1)), X(i, s)); // chain
      if (i + 1 < k) for (let s = lo[i] + 1; s <= hi[i]; s++) add(neg(X(i, s)), X(i + 1, s + b[i] + 1)); // order
      if (USE_S) for (let s = lo[i]; s <= hi[i]; s++) {
        const sv = 2 * (sb[i] + s - lo[i]);
        const A = X(i, s), B = X(i, s + 1);
        add(sv ^ 1, A); add(sv ^ 1, neg(B)); add(sv, neg(A), B);
        for (let t = 0; t < b[i]; t++) add(sv ^ 1, 2 * ln.cell(s + t));
        if (s >= 1) add(sv ^ 1, 2 * ln.cell(s - 1) + 1);
        if (s + b[i] < n) add(sv ^ 1, 2 * ln.cell(s + b[i]) + 1);
      }
      for (let c = lo[i]; c <= hi[i] + b[i] - 1; c++) {
        const A = X(i, c - b[i] + 1), B = X(i, c + 1);
        if (NOY) {
          add(neg(A), B, 2 * ln.cell(c)); // block i must cover c
          for (let s2 = Math.max(lo[i], c - b[i] + 1); s2 <= Math.min(hi[i], c); s2++) cover[c].push(2 * (sb[i] + s2 - lo[i]));
          continue;
        }
        const y = 2 * (yb[i] + c - lo[i]);
        add(y ^ 1, A); add(y ^ 1, neg(B)); add(y, neg(A), B);
        add(y ^ 1, 2 * ln.cell(c));
        cover[c].push(y);
      }
    }
    for (let c = 0; c < n; c++) add(2 * ln.cell(c) ^ 1, ...cover[c]);
  });
  if (cells) for (let c = 0; c < w * h; c++) if (cells[c]) sat.addClause([2 * c + (cells[c] === 1 ? 0 : 1)]);
  // cell phase default: empty
  return sat;
}
