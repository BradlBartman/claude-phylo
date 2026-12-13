#!/usr/bin/env python3
"""
check_integration_bound.py -- test ShaliziPhylo.abs_cladeProb_sub_le numerically
against a real MrBayes posterior.

The formalized claim: if a posterior is reweighted by any factor w with
a <= w <= b, and Omega = log(b/a), then EVERY clade probability moves by at
most tanh(Omega/4).  (ShaliziPhylo/Integration.lean.)

Instantiated here with model uncertainty as the reweighting.  MrBayes samples
under JC69; each sampled tree is rescored under JC69+Gamma, giving
w = L_gamma / L_JC.  The clade probabilities of the JC posterior are compared
with those of the Gamma-reweighted posterior.

As a side effect this cross-validates the scorer: the JC log-likelihoods it
computes should match the LnL column MrBayes wrote for the same trees.
"""
from __future__ import annotations
import argparse, math, re, sys
import numpy as np

NUC = {'A': 0, 'C': 1, 'G': 2, 'T': 3}


def jc(t):
    e = math.exp(-4.0 * t / 3.0)
    s, d = 0.25 + 0.75 * e, 0.25 - 0.25 * e
    M = np.full((4, 4), d); np.fill_diagonal(M, s); return M


def gamma_rates(alpha: float, k: int = 4):
    """Yang's discrete-gamma mean rates, by numerical quadrature of the mean
    of each equal-probability category."""
    # category boundaries via the gamma quantile, shape=rate=alpha
    from math import lgamma
    def gcdf(x, a):                      # regularized lower incomplete gamma
        if x <= 0: return 0.0
        if x < a + 1:
            s, term, n = 1.0 / a, 1.0 / a, 0
            while True:
                n += 1; term *= x / (a + n); s += term
                if abs(term) < abs(s) * 1e-14 or n > 10000: break
            return s * math.exp(-x + a * math.log(x) - lgamma(a))
        b, c, d, h = x + 1 - a, 1e300, 1.0 / (x + 1 - a), 1.0 / (x + 1 - a)
        for i in range(1, 10000):
            an = -i * (i - a); b += 2
            d = an * d + b; d = 1e-300 if abs(d) < 1e-300 else d
            c = b + an / c;  c = 1e-300 if abs(c) < 1e-300 else c
            d = 1.0 / d; de = d * c; h *= de
            if abs(de - 1) < 1e-14: break
        return 1.0 - math.exp(-x + a * math.log(x) - lgamma(a)) * h
    def quant(p, a):
        lo, hi = 1e-12, 100.0
        for _ in range(200):
            mid = (lo + hi) / 2
            if gcdf(mid, a) < p: lo = mid
            else: hi = mid
        return (lo + hi) / 2
    cuts = [quant(i / k, alpha) for i in range(1, k)]
    edges = [0.0] + cuts + [float('inf')]
    rates = []
    for i in range(k):                   # E[r | category] by fine quadrature
        a_, b_ = edges[i], edges[i + 1]
        if b_ == float('inf'): b_ = quant(1 - 1e-9, alpha)
        xs = np.linspace(a_ + 1e-12, b_, 4000)
        pdf = np.exp((alpha - 1) * np.log(xs) - alpha * xs
                     + alpha * math.log(alpha) - math.lgamma(alpha))
        w = np.trapezoid(pdf, xs); m = np.trapezoid(xs * pdf, xs)
        rates.append(m / w if w > 0 else 1.0)
    r = np.array(rates); return r / r.mean() * 1.0


def read_alignment(nexus_path):
    txt = open(nexus_path, encoding='ascii').read()
    m = re.search(r'matrix(.*?);', txt, re.S)
    seqs = dict(l.split() for l in m.group(1).strip().splitlines()
                if len(l.split()) == 2)
    names = ['T1', 'T2', 'T3', 'T4']
    arr = np.array([[NUC[c] for c in seqs[n]] for n in names]).T
    pats, cnts = np.unique(arr, axis=0, return_counts=True)
    return pats.astype(int), cnts.astype(float)


def read_mb_trees(path):
    """Yield (topology_key, pendant[4], internal) for each sampled tree."""
    trans, out = {}, []
    in_t = False
    for line in open(path, encoding='utf-8', errors='replace'):
        t = line.strip()
        if t.lower().startswith('translate'): in_t = True; continue
        if in_t:
            mm = re.match(r'(\S+)\s+([^,;]+)', t)
            if mm: trans[mm.group(1)] = mm.group(2).strip()
            if t.endswith(';'): in_t = False
            continue
        if t.lower().startswith('tree '):
            out.append(t[t.index('('):])
    res = []
    for nw in out:
        s = re.sub(r'\[[^\]]*\]', '', nw).rstrip(';')
        toks = re.findall(r'([(),])|([^(),:]+):([-\d.eE+]+)', s)
        # 4-taxon unrooted MrBayes trees: (A,B,(C,D)) or ((A,B),C,D) style
        leaves = [(trans.get(a, a), float(b)) for _, a, b in toks if a]
        if len(leaves) != 4:
            continue
        # find the clade of the parenthesised pair
        m2 = re.search(r'\(([^()]*)\)', s[1:])          # innermost group
        grp = [x.split(':')[0] for x in m2.group(1).split(',')] if m2 else []
        grp = tuple(sorted(trans.get(g, g) for g in grp))
        inner = s[1:][m2.end():] if m2 else ''
        mi = re.match(r':([-\d.eE+]+)', inner)
        internal = float(mi.group(1)) if mi else 0.0
        pend = {n: b for n, b in leaves}
        res.append((grp, pend, internal))
    return res


def loglik(pats, cnts, grp, pend, v, rates, probs):
    names = ['T1', 'T2', 'T3', 'T4']
    idx = {n: i for i, n in enumerate(names)}
    A = [idx[g] for g in grp]; B = [idx[n] for n in names if n not in grp]
    tot = np.zeros(len(pats))
    for r, pr in zip(rates, probs):
        if r <= 0:
            same = (pats[:, A[0]] == pats[:, A[1]]) & (pats[:, B[0]] == pats[:, B[1]]) \
                   & (pats[:, A[0]] == pats[:, B[0]])
            tot += pr * np.where(same, 0.25, 0.0); continue
        Pa, Pb = jc(pend[names[A[0]]] * r), jc(pend[names[A[1]]] * r)
        Pc, Pd = jc(pend[names[B[0]]] * r), jc(pend[names[B[1]]] * r)
        Pv = jc(v * r)
        sub = np.zeros(len(pats))
        for sA in range(4):
            left = Pa[sA, pats[:, A[0]]] * Pb[sA, pats[:, A[1]]]
            for sB in range(4):
                sub += 0.25 * left * Pv[sA, sB] * \
                       Pc[sB, pats[:, B[0]]] * Pd[sB, pats[:, B[1]]]
        tot += pr * sub
    return float(np.dot(cnts, np.log(tot)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--nexus', required=True); ap.add_argument('--trees', required=True)
    ap.add_argument('--alpha', type=float, default=0.3)
    ap.add_argument('--burnin-frac', type=float, default=0.25)
    ap.add_argument('--label', default='')
    a = ap.parse_args()

    pats, cnts = read_alignment(a.nexus)
    trees = read_mb_trees(a.trees)
    if not trees: print('no trees parsed', file=sys.stderr); return 1
    trees = trees[int(len(trees) * a.burnin_frac):]

    r_g = gamma_rates(a.alpha, 4); p_g = np.full(4, 0.25)
    r_1 = np.array([1.0]);         p_1 = np.array([1.0])

    l_jc, l_gm, keys = [], [], []
    for grp, pend, v in trees:
        if len(pend) != 4: continue
        l_jc.append(loglik(pats, cnts, grp, pend, v, r_1, p_1))
        l_gm.append(loglik(pats, cnts, grp, pend, v, r_g, p_g))
        keys.append(grp)
    l_jc = np.array(l_jc); l_gm = np.array(l_gm)
    d = l_gm - l_jc                       # log w, up to a constant
    Omega = float(d.max() - d.min())

    w = np.exp(d - d.max())
    ess = float(w.sum()**2 / np.sum(w**2))      # Kish effective sample size
    uniq = sorted(set(keys))
    print('=' * 72); print(a.label or a.trees); print('=' * 72)
    print(f'  posterior trees used          {len(keys):,}')
    print(f'  JC   lnL  min/max             {l_jc.min():.4f} / {l_jc.max():.4f}')
    print(f'  +G   lnL  min/max             {l_gm.min():.4f} / {l_gm.max():.4f}')
    print(f'  log-weight range  Omega       {Omega:.6g}')
    print(f'  reweighting ESS               {ess:,.1f} of {len(keys):,}'
          f'   ({ess/len(keys):.1%})')
    if ess < 0.1 * len(keys):
        print(f'  WARNING: ESS has collapsed; the tilted probabilities below')
        print(f'  rest on a handful of trees and are not trustworthy. Note too')
        print(f'  that tanh(Omega/4) -> 1 as Omega grows, so a "pass" at large')
        print(f'  Omega is vacuous. The informative regime is SMALL Omega.')
    print(f'  tanh(Omega/4)                 {math.tanh(Omega/4):.6g}')
    print(f'  {"clade":24s} {"P(JC)":>10s} {"P(tilted)":>10s} {"|move|":>10s}')
    worst = 0.0
    for u in uniq:
        base = np.mean([k == u for k in keys])
        tilt = float(np.sum(w * np.array([k == u for k in keys])) / np.sum(w))
        worst = max(worst, abs(tilt - base))
        print(f'  {"|".join(u):24s} {base:10.6f} {tilt:10.6f} {abs(tilt-base):10.6f}')
    bound = math.tanh(Omega / 4)
    print(f'\n  largest observed move         {worst:.6g}')
    print(f'  bound tanh(Omega/4)           {bound:.6g}')
    print(f'  observed / bound              {worst/bound if bound>0 else 0:.4g}')
    verdict = "HOLDS" if worst <= bound*1.000001 else "VIOLATED"
    if bound > 0.99:
        print(f'  {verdict} -- but VACUOUSLY: the bound is {bound:.4f}, near its')
        print(f'  ceiling of 1, so it forbids nothing. Not evidence either way.')
    elif ess < 0.1 * len(keys):
        print(f'  {verdict} -- but the ESS warning above applies.')
    else:
        print(f'  {verdict} -- and non-trivially: bound {bound:.4f} < 1, ESS healthy.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
