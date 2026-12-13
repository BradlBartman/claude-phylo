#!/usr/bin/env python3
"""Read MrBayes .parts/.tstat and report the posterior probability of each
nontrivial split for a 4-taxon analysis."""
import sys, os, re

NAMES = {'..**': '(T1,T2)|(T3,T4)', '.*.*': '(T1,T3)|(T2,T4)',
         '.**.': '(T1,T4)|(T2,T3)'}

def read(stem):
    parts = {}
    pf, tf = stem + '.parts', stem + '.tstat'
    if not (os.path.exists(pf) and os.path.exists(tf)):
        return None
    for line in open(pf, encoding='ascii', errors='replace'):
        m = re.match(r'(\d+)\s+([.*]+)\s*$', line.strip())
        if m: parts[m.group(1)] = m.group(2)
    probs = {}
    for line in open(tf, encoding='ascii', errors='replace'):
        t = line.strip()
        if t.startswith('[') or t.startswith('ID'): continue
        f = t.split()
        if len(f) >= 3:
            try: probs[f[0]] = float(f[2])
            except ValueError: pass
    out = {}
    for pid, pat in parts.items():
        if pat.count('*') == 2 and pat[0] == '.':
            out[NAMES.get(pat, pat)] = probs.get(pid, 0.0)
    return out

if __name__ == '__main__':
    print(f"{'run':14s} {'(T1,T2)|(T3,T4)':>17s} {'(T1,T3)|(T2,T4)':>17s} "
          f"{'(T1,T4)|(T2,T3)':>17s}   winner")
    print('-' * 80)
    for stem in sys.argv[1:]:
        r = read(stem)
        if r is None:
            print(f"{os.path.basename(stem):14s}  (incomplete)"); continue
        vals = [r.get('(T1,T2)|(T3,T4)', 0.0), r.get('(T1,T3)|(T2,T4)', 0.0),
                r.get('(T1,T4)|(T2,T3)', 0.0)]
        keys = ['(T1,T2)|(T3,T4)', '(T1,T3)|(T2,T4)', '(T1,T4)|(T2,T3)']
        w = keys[vals.index(max(vals))]
        star = ' <-- TRUE' if w == '(T1,T2)|(T3,T4)' else ' <-- WRONG'
        print(f"{os.path.basename(stem):14s} {vals[0]:17.6f} {vals[1]:17.6f} "
              f"{vals[2]:17.6f}   {w}{star}")
