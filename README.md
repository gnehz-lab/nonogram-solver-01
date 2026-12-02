# Nonogram solver (make.fun nonogram-solver-01)

Run: `node main.ts` (Node 22; reads `$MAKEFUN_INPUT_DIR` (default `/input`) `/<id>/puzzle.txt`, writes
`$MAKEFUN_OUTPUT_DIR` (default `/output`) `/<id>/solution.txt`). Only node built-ins, no dependencies.

## Approach
Dense random puzzles of side 60-70 (density ~0.5) give line solving almost nothing, and plain search/probing or plain
CDCL does not finish them. What works is *belief propagation as a guide* plus CDCL that may retract the guide:

1. `solver.mjs` `Solver`: exact line solver (O(n*k) DP) with a dirty-line queue, trail-based undo. Root propagation.
2. `bp.mjs`: sum-product belief propagation with every row/column as an exact factor (forward/backward DP over block
   start positions). Gives P(cell filled) for each cell.
3. Decimation: repeatedly fix the most confident cells (5% of the unknowns per round), propagate exactly with the line
   solver (a failed single-cell fix flips it), re-run BP warm-started. Stops at 15% unknown, or at the first batch that
   proves an earlier decision wrong (that batch is dropped).
4. `encode.mjs` + `sat.mjs`: CNF of the problem (cell vars, order vars "start_i >= s", start vars "start_i == s"), built
   when 30% of the cells are fixed (earlier decisions are units). A small CDCL solver (2-watched literals, 1UIP with
   recursive minimisation, VSIDS on cell variables only, BP phases, Luby restarts, LBD clause deletion with arena
   compaction).
5. **Assumption repair** (new): all later BP decisions are *assumptions* of the CDCL, asserted in ordered groups of ~60
   per decision level. A conflict among assumption levels yields an unsat core; the latest (= least confident) decision
   in the core is dropped and only the groups from there on are re-asserted. Learnt clauses never depend on the
   assumptions, so they all stay valid. This lets one CDCL run both repair wrong BP decisions (hundreds of drops are
   cheap) and search the remaining free cells. Previously a wrong decision aborted the whole attempt.
6. Portfolio (`solveAll`): every puzzle first gets one cheap attempt (6M work units); unsolved puzzles then get further
   attempts with different decimation parameters / perturbed BP start (budget = remaining / unsolved / 2, 8M..45M),
   until a global deterministic work budget (120M units, ~0.25 us each, ~26-28 s) is spent.

Determinism: no clock/env/randomness. Budgets are work counters (propagations + watch visits/50 + BP iterations + line
solves); the only PRNG is an LCG with constant seeds. The solve runs in a worker thread (`worker.mjs`) with a small
young generation; peak RSS was ~180 MB.

## Results (this box, 1 process, wall time of the whole 10-puzzle set)
* Easy sets (most of them): 2-3.5 s, 10/10.
* Hold-out sets s25..s40 (160 puzzles, never used for tuning): 152/160 solved (worst set ~27 s with 4 sets running in parallel). Previous version
  (3ac5c93): 153/160. The failing puzzles (s25 x3, s28, s29 x2, s33, s40) are the stubborn tail.
* The "hard" set (10 puzzles that the previous version could not solve; all 10 share one budget here): 4/10; run one
  at a time with the full budget about 5-6 of them are solved (single attempts need 5-40M work units, the stubborn ones
  more than 100M, with high variance between seeds/parameters).
* Two runs give byte-identical output (`diff -r`).

## What was tried without gain (see git history/notes)
Reinforced BP (fewer violated lines but no better decimation/CDCL guide), cell-only learnt clauses, restart/decay/
phase variations (all within noise), persistent learnt clauses across restarts (slower than a CNF built at a BP-fixed
base state), plain BP-guided CDCL without assumptions.
