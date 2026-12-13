#!/usr/bin/env python3
"""
calibration.py -- is MrBayes's topology posterior calibrated when the sites are
not independent?

Two conditions carrying IDENTICAL information:
  iid50  : 50 independent site columns.
  block  : the same 50 columns, each repeated 20 times -> n = 1000 sites whose
           effective sample size is still 50.
The model treats all 1000 as independent, so `block` should be overconfident by
construction.  `Dependence.lean` / `Mixing.lean` formalize the variance
inflation; calibration itself is NOT formalized (Mathlib has no CLT for
dependent sequences), so this is an empirical check of the practical claim.

Reported:
  coverage    -- how often the truth lies in the 95% credible set.  A blunt
                 instrument with only three topologies, so also:
  conf-wrong  -- how often the method gives the truth <= 5% posterior.  For a
                 calibrated method that is at most 5%.
  calibration -- bin replicates by the PP the method assigns to its WINNER,
                 then compare that with how often the winner is actually right.
                 Calibrated means accuracy ~ asserted confidence; overconfident
                 means accuracy well below it.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from read_mb_splits import read

TRUE = '(T1,T2)|(T3,T4)'
KEYS = [TRUE, '(T1,T3)|(T2,T4)', '(T1,T4)|(T2,T3)']


def collect(cond, reps):
    rows = []
    for i in range(reps):
        r = read(f"{cond}_{i}")
        if r is None:
            continue
        pp = {k: r.get(k, 0.0) for k in KEYS}
        tot = sum(pp.values())
        if tot <= 0:
            continue
        pp = {k: v / tot for k, v in pp.items()}          # renormalise
        win = max(pp, key=pp.get)
        rows.append((pp[TRUE], win, pp[win], pp))
    return rows


def wilson(k, n):
    """95% Wilson interval, so small-sample claims are not overstated."""
    if n == 0:
        return (0.0, 0.0)
    import math
    z = 1.959964
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def covered(pp_true, pp, level=0.95):
    order = sorted(pp.items(), key=lambda kv: -kv[1])
    cum = 0.0
    for k, v in order:
        cum += v
        if k == TRUE:
            return True
        if cum >= level:
            return False
    return True


def main():
    reps = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    conds = sys.argv[2:] or ['c2_iid50', 'c2_block']
    store = {}
    print(f"{'condition':12s} {'reps':>5s} {'coverage95':>22s} {'conf-wrong':>22s}"
          f" {'mean PP(true)':>14s}")
    print('-' * 80)
    for cond in conds:
        rows = collect(cond, reps)
        store[cond] = rows
        n = len(rows)
        if not n:
            print(f"{cond:12s}  (no runs)"); continue
        cov = sum(1 for pt, w, pw, pd in rows if covered(pt, pd))
        cw = sum(1 for pt, w, pw, pd in rows if pt <= 0.05)
        lo, hi = wilson(cov, n); lo2, hi2 = wilson(cw, n)
        mp = sum(pt for pt, _, _, _ in rows) / n
        print(f"{cond:12s} {n:5d}   {cov/n:6.1%} [{lo:.1%},{hi:.1%}]"
              f"   {cw/n:6.1%} [{lo2:.1%},{hi2:.1%}] {mp:14.4f}")

    print('\nCalibration: bin by the confidence the method asserts in its winner.')
    print(f"{'condition':12s} {'bin':>14s} {'reps':>5s} {'asserted':>9s} "
          f"{'actual':>8s}  gap")
    print('-' * 70)
    bins = [(0.0, 0.5), (0.5, 0.9), (0.9, 0.99), (0.99, 1.0001)]
    for cond in conds:
        rows = store.get(cond, [])
        for lo_, hi_ in bins:
            sel = [r for r in rows if lo_ <= r[2] < hi_]
            if not sel:
                continue
            asserted = sum(r[2] for r in sel) / len(sel)
            actual = sum(1 for r in sel if r[1] == TRUE) / len(sel)
            gap = actual - asserted
            flag = '  <-- overconfident' if gap < -0.10 else ''
            print(f"{cond:12s} {f'[{lo_:.2f},{hi_:.2f})':>14s} {len(sel):5d} "
                  f"{asserted:9.3f} {actual:8.3f}  {gap:+.3f}{flag}")
    print('\nA calibrated method has actual ~ asserted. A negative gap means the')
    print('stated posterior probability is not earned by the data.')


if __name__ == '__main__':
    main()
