#!/usr/bin/env python3
"""
analyze_beast2.py -- read a BEAST 2 .trees file and report, for a 4-taxon
analysis, the unrooted topology of every sample, the length of the single
internal edge, and the realised topology-change rate.

BEAST's operator table reports Pr(acc|m) for SubtreeSlide, but most accepted
slides only move a node height; they do not change the topology.  So the
acceptance rate is NOT the escape rate, and the escape rate has to be counted
from the sampled trees.

The internal edge of the unrooted tree is the sum of the branch lengths of the
internal non-root nodes whose clade is a nontrivial split (size 2 of 4).  For a
balanced rooted tree ((a,b):x,(c,d):y) that is x + y; for a caterpillar
(((a,b):x,c):y,d) it is x, because the {a,b,c} node's split is trivial.
"""
from __future__ import annotations
import argparse, re, sys


def parse_newick(s: str):
    """Return (clade frozenset, branch length, list of internal (clade,len))."""
    s = s.strip().rstrip(';')
    pos = 0
    internals: list[tuple[frozenset, float]] = []

    def node():
        nonlocal pos
        if s[pos] == '(':
            pos += 1
            kids = []
            while True:
                kids.append(node())
                if s[pos] == ',':
                    pos += 1
                else:
                    break
            assert s[pos] == ')', s[pos:pos+20]
            pos += 1
            # optional label
            while pos < len(s) and s[pos] not in ':,)[':
                pos += 1
            if pos < len(s) and s[pos] == '[':          # BEAST annotation
                depth = 0
                while pos < len(s):
                    if s[pos] == '[': depth += 1
                    elif s[pos] == ']':
                        depth -= 1
                        if depth == 0: pos += 1; break
                    pos += 1
            blen = 0.0
            if pos < len(s) and s[pos] == ':':
                pos += 1
                m = re.match(r'-?[\d.eE+-]+', s[pos:]); blen = float(m.group()); pos += m.end()
            clade = frozenset().union(*[k[0] for k in kids])
            internals.append((clade, blen))
            return clade, blen
        # leaf
        m = re.match(r"[^,:)\[]+", s[pos:]); name = m.group().strip(); pos += m.end()
        if pos < len(s) and s[pos] == '[':
            depth = 0
            while pos < len(s):
                if s[pos] == '[': depth += 1
                elif s[pos] == ']':
                    depth -= 1
                    if depth == 0: pos += 1; break
                pos += 1
        blen = 0.0
        if pos < len(s) and s[pos] == ':':
            pos += 1
            m = re.match(r'-?[\d.eE+-]+', s[pos:]); blen = float(m.group()); pos += m.end()
        return frozenset([name]), blen

    root_clade, _ = node()
    return root_clade, internals


def topo_and_internal(newick: str, ntax: int = 4):
    root, internals = parse_newick(newick)
    n = len(root)
    split, length = None, 0.0
    for clade, blen in internals:
        k = len(clade)
        if k == n:                      # the root itself
            continue
        if 2 <= k <= n - 2:             # nontrivial split
            key = min(tuple(sorted(clade)), tuple(sorted(root - clade)))
            split = key if split is None else split
            length += blen
    return split, length


def read_trees(path: str):
    trans, out = {}, []
    in_trans = False
    for line in open(path, encoding='utf-8', errors='replace'):
        t = line.strip()
        if t.lower().startswith('translate'):
            in_trans = True; continue
        if in_trans:
            if t.startswith(';') or t == '':
                in_trans = False; continue
            m = re.match(r'(\S+)\s+(\S+?),?;?$', t)
            if m: trans[m.group(1)] = m.group(2).rstrip(',').rstrip(';')
            if t.endswith(';'): in_trans = False
            continue
        if t.lower().startswith('tree '):
            nw = t[t.index('('):]
            out.append(nw)
    return trans, out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('trees'); ap.add_argument('--window', type=float, required=True)
    ap.add_argument('--log-every', type=int, required=True)
    ap.add_argument('--slide-share', type=float, default=0.29412)
    ap.add_argument('--label', default='')
    a = ap.parse_args()

    trans, newicks = read_trees(a.trees)
    if not newicks:
        print('no trees found', file=sys.stderr); return 1
    topos, lens = [], []
    for nw in newicks:
        sp, L = topo_and_internal(nw)
        if trans:
            sp = tuple(sorted(trans.get(x, x) for x in sp))
        topos.append(sp); lens.append(L)

    n = len(topos)
    changes = sum(1 for i in range(1, n) if topos[i] != topos[i-1])
    gens = (n - 1) * a.log_every
    from collections import Counter
    c = Counter(topos)
    dom, dom_n = c.most_common(1)[0]
    p_tube = sum(1 for L in lens if L < a.window) / n
    lens_sorted = sorted(lens)

    print('=' * 72)
    print(f'{a.label or a.trees}')
    print('=' * 72)
    print(f'  samples                      {n:,} (every {a.log_every} gens, {gens:,} total)')
    print(f'  distinct topologies          {len(c)}')
    for t, k in c.most_common(3):
        print(f'     {"|".join(t):22s} {k:>9,}  ({k/n:.6f})')
    print(f'  internal edge  min/med/max   {lens_sorted[0]:.6g} / '
          f'{lens_sorted[n//2]:.6g} / {lens_sorted[-1]:.6g}')
    print(f'  pi(tube) = P(edge < {a.window})   {p_tube:.6g}'
          + ('' if p_tube > 0 else f'   (0 of {n:,}; rule of three < {3/n:.3g})'))
    print(f'  topology changes observed    {changes:,}')
    if changes:
        rate = changes / gens
        print(f'  measured escape rate         {rate:.6g} per generation'
              f'  -> {1/rate:,.0f} gens')
    else:
        print(f'  measured escape rate         0 in {gens:,} generations')
    p_use = p_tube if p_tube > 0 else 3.0 / n
    bound = a.slide_share * p_use
    print(f'  BOUND  ws * pi(tube)         {bound:.6g}'
          f'  -> {1/bound:,.0f} gens')
    if changes:
        r = (changes / gens) / bound
        print(f'  measured / bound             {r:.4f}   (theorem requires <= 1)')
        print(f'  {"HOLDS" if r <= 1.02 else "VIOLATED"}'
              f'   -- conservative by {1/r:.2f}x' if r <= 1.02 else '  VIOLATED')
    else:
        print(f'  no escapes; bound said >= {1/bound:,.0f} gens: CONSISTENT')
    print()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
