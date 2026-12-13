#!/usr/bin/env python3
"""Credible-set coverage for the 4-taxon dependence experiment."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from read_mb_splits import read

TRUE = '(T1,T2)|(T3,T4)'
KEYS = [TRUE, '(T1,T3)|(T2,T4)', '(T1,T4)|(T2,T3)']


def covered(r, level=0.95):
    pp = sorted(((r.get(k, 0.0), k) for k in KEYS), reverse=True)
    cum = 0.0
    for p, k in pp:
        cum += p
        if k == TRUE:
            return True
        if cum >= level:
            return False
    return True


def main():
    reps = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    print(f"{'condition':16s} {'n':>6s} {'n_eff':>7s}  reps  cov  coverage"
          f"   mean PP(true)  median PP(true)")
    print('-' * 92)
    for cond, n, neff in (('dep_iid50', 50, 50), ('dep_block', 1000, 50),
                          ('dep_iid1000', 1000, 1000)):
        cov = tot = 0; pps = []
        for i in range(reps):
            r = read(f"{cond}_{i}")
            if r is None:
                continue
            tot += 1
            cov += 1 if covered(r) else 0
            pps.append(r.get(TRUE, 0.0))
        if not tot:
            print(f"{cond:16s}  (no runs found)"); continue
        pps.sort()
        print(f"{cond:16s} {n:6d} {neff:7d}  {tot:4d}  {cov:3d}  {cov/tot:7.1%}"
              f"   {sum(pps)/tot:13.4f}  {pps[tot//2]:15.4f}")
    print()
    print("A calibrated 95% credible set covers the truth 95% of the time.")
    print("dep_block carries the SAME information as dep_iid50 -- 50 independent")
    print("draws, each site repeated 20 times -- but the model treats all 1000")
    print("sites as independent, so its credible sets are 20x too sharp.")


if __name__ == '__main__':
    main()
