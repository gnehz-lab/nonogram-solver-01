// CNF encoding of a nonogram. Vars 0..w*h-1 are cells (true = filled). For every block, order variables
// X(i,s) = "start_i >= s" and start variables S(i,s) = "start_i == s".
import { Sat } from './sat.mjs';

const TRUE = -1, FALSE = -2;

export function buildSat(p, cells) {
  const { w, h } = p;
  const lines = [];
  for (let r = 0; r < h; r++) lines.push({ clue: p.rows[r], n: w, cell: (j) => r * w + j });
  for (let c = 0; c < w; c++) lines.push({ clue: p.cols[c], n: h, cell: (j) => j * w + c });
  // first pass: count variables
  let nv = w * h;
  const plan = lines.map((ln) => {
    const k = ln.clue.length, n = ln.n, b = ln.clue;
    const lo = new Array(k), hi = new Array(k), xb = new Array(k), sb = new Array(k);
    let pre = 0; const suf = new Array(k + 1).fill(0);
    for (let i = k - 1; i >= 0; i--) suf[i] = suf[i + 1] + b[i];
    for (let i = 0; i < k; i++) {
      lo[i] = pre; pre += b[i] + 1;
      hi[i] = n - suf[i] - (k - 1 - i);
      xb[i] = nv; nv += Math.max(0, hi[i] - lo[i]); // X(i,s) for s in lo+1..hi
      sb[i] = nv; nv += hi[i] - lo[i] + 1; // S(i,s): start == s
    }
    return { lo, hi, xb, sb };
  });
  const sat = new Sat(nv);
  lines.forEach((ln, li) => {
    const { lo, hi, xb, sb } = plan[li];
    const k = ln.clue.length, n = ln.n, b = ln.clue;
    const X = (i, s) => (s <= lo[i] ? TRUE : s > hi[i] ? FALSE : 2 * (xb[i] + s - lo[i] - 1));
    const neg = (l) => (l === TRUE ? FALSE : l === FALSE ? TRUE : l ^ 1);
    const buf = [0, 0, 0];
    const add = (x, y, z = FALSE) => {
      if (x === TRUE || y === TRUE || z === TRUE) return;
      let m = 0;
      if (x !== FALSE) buf[m++] = x;
      if (y !== FALSE) buf[m++] = y;
      if (z !== FALSE) buf[m++] = z;
      buf.length = m;
      sat.addClause(buf);
    };
    const cover = new Array(n); for (let j = 0; j < n; j++) cover[j] = [];
    for (let i = 0; i < k; i++) {
      const bi = b[i];
      for (let s = lo[i]; s < hi[i]; s++) add(neg(X(i, s + 1)), X(i, s)); // chain: start >= s+1 implies start >= s
      if (i + 1 < k) for (let s = lo[i] + 1; s <= hi[i]; s++) add(neg(X(i, s)), X(i + 1, s + bi + 1)); // order
      for (let s = lo[i]; s <= hi[i]; s++) { // S(i,s): start == s
        const sv = 2 * (sb[i] + s - lo[i]);
        const A = X(i, s), B = X(i, s + 1);
        add(sv ^ 1, A); add(sv ^ 1, neg(B)); add(sv, neg(A), B);
        for (let t = 0; t < bi; t++) add(sv ^ 1, 2 * ln.cell(s + t));
        if (s >= 1) add(sv ^ 1, 2 * ln.cell(s - 1) + 1);
        if (s + bi < n) add(sv ^ 1, 2 * ln.cell(s + bi) + 1);
      }
      for (let c = lo[i]; c <= hi[i] + bi - 1; c++) {
        add(neg(X(i, c - bi + 1)), X(i, c + 1), 2 * ln.cell(c)); // block i must cover c
        for (let s2 = Math.max(lo[i], c - bi + 1); s2 <= Math.min(hi[i], c); s2++) cover[c].push(2 * (sb[i] + s2 - lo[i]));
      }
    }
    for (let c = 0; c < n; c++) { // a filled cell is covered by some block
      const cl = cover[c]; cl.push(2 * ln.cell(c) ^ 1);
      sat.addClause(cl);
    }
  });
  if (cells) for (let c = 0; c < w * h; c++) if (cells[c]) sat.addClause([2 * c + (cells[c] === 1 ? 0 : 1)]);
  // cell phase default: empty
  return sat;
}
