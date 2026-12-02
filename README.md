# Nonogram solver (make.fun nonogram-solver-01)

Run: `node main.ts` (Node 22; reads `$MAKEFUN_INPUT_DIR` (default `/input`) `/<id>/puzzle.txt`, writes
`$MAKEFUN_OUTPUT_DIR` (default `/output`) `/<id>/solution.txt`). Only node built-ins, no dependencies.

## Approach
Dense random puzzles of side 60-70 (density ~0.5) give line solving almost nothing, and plain search/probing or plain
CDCL does not finish them. What works is *belief propagation as a guide*:

1. `solver.mjs` `Solver`: exact line solver (O(n*k) DP) with a dirty-line queue, trail-based undo. Root propagation.
2. `bp.mjs`: sum-product belief propagation with every row/column as an exact factor (forward/backward DP over block
   start positions). Gives P(cell filled) for each cell; converges to near-solutions (about 5% of lines violated when
   rounded).
3. Decimation: repeatedly fix the most confident cells (batch = a fraction of the unknowns), propagate exactly with
   the line solver (a failed single-cell fix flips it), re-run BP warm-started.
4. `encode.mjs` + `sat.mjs`: CNF encoding of the remaining problem (cell vars, order vars "start_i >= s", start vars
   "start_i == s") and a small CDCL solver (2-watched literals + binary lists, 1UIP, VSIDS, phase saving, Luby
   restarts, LBD clause deletion). The initial phase/activity of cell variables come from BP, so CDCL starts at the BP
   near-solution and repairs it (often 0-300 conflicts).
5. Portfolio: all puzzles first get a cheap attempt; unsolved ones then cycle through different decimation
   parameters (batch size, how far to decimate, damping), then repeat with perturbed BP initial messages and 2x CDCL
   budget, until a global deterministic work budget (propagation-equivalents) is spent.

Determinism: no clock/env/randomness. Budgets are work counters (propagations, BP iterations); the only PRNG is an LCG
with constant seeds. The solve runs in a worker thread (`worker.mjs`) with a small young generation to keep RSS ~180 MB.

## Results (measured 2026-12-02, one process pinned to one CPU, wall time of the whole 10-puzzle set)
* Practice set: 10/10 (score 1,000,000), ~3.5 s.
* 40 locally generated sets (s1-s40, 400 puzzles, drawn with the kit's generator): 382/400 solved.
  Hold-out sets s25-s40 (never used for tuning): 153/160.
* Easy sets finish in ~3-5 s; a set with a stubborn puzzle spends the full work budget (~17-21 s here).
* Peak RSS under 200 MB. Two runs produce byte-identical output (`diff -r`).
