#!/usr/bin/env python3
"""
validate_escape_time.py -- does the bound hold, and how tight is it?

Builds a real Metropolis sampler on 4-taxon unrooted tree space with a genuine
Jukes-Cantor phylogenetic likelihood, using the two operator classes the theorem
distinguishes, then MEASURES the equilibrium escape rate and compares it with
the bound of `ShaliziPhylo.escape_time_ge_of_mixture`.

State: a topology (one of 3) plus 4 pendant branch lengths indexed by taxon and
1 internal branch length.  Prior: Exp(10) per branch, uniform on topologies.

Operators:
  * `slide` -- the WALL-CROSSING move.  Propose v' = v + U(-w, w) on the
    internal branch; if v' < 0, reflect to v'' = -v' and switch to one of the
    two alternative topologies.  Symmetric, so the Hastings ratio is 1.  A
    topology change needs v + v'' < w, hence v < w: this is exactly
    `WallConfined` with tube = {internal branch < w}, and it is how a
    height-crossing proposal changes topology in BEAST (subtree-slide) and
    MrBayes (the extending/LOCAL family).
  * `jump` -- propose one of the other two topologies, keeping branch lengths.
    An SPR / Wilson-Balding analogue: no wall crossing, acceptance is a
    likelihood ratio.
  * `pendant` -- sliding-window moves on pendant branches.  Cannot change
    topology, so they only dilute the topology moves (the `--other-weight` of
    escape_time.py).

A PREDICTION to test, not a fit.  For this slide move the one-step escape
probability from internal length v is (w - v) / (2w) for v < w, so the true
escape rate is

    integral_0^w f(v) (w-v)/(2w) dv  ~  f(0) * w / 4  =  pi(tube w) / 4

while the bound uses pi(tube w).  So the bound should be conservative by a
factor of about 4 from that geometric term alone.  On top of it sits the
ACCEPTANCE probability on crossing, which `flowOut_le_wall` deliberately
ignores so that the bound holds for every acceptance rule -- so the measured
conservatism should be 4x or more, and can be far more.  A measured per-basin
rate ABOVE the bound would REFUTE the theorem.
"""

from __future__ import annotations

import argparse
import itertools
import math

import numpy as np

# topology t: ((a,b),(c,d)) -- taxa a,b attach to internal node A; c,d to B
TOPOS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


# ------------------------------------------------------------------ likelihood

def jc_mat(t: float) -> np.ndarray:
    """Jukes-Cantor transition matrix."""
    e = math.exp(-4.0 * t / 3.0)
    same, diff = 0.25 + 0.75 * e, 0.25 - 0.25 * e
    M = np.full((4, 4), diff)
    np.fill_diagonal(M, same)
    return M


def log_lik(patterns: np.ndarray, counts: np.ndarray, topo: int,
            pend: np.ndarray, v: float) -> float:
    """Log likelihood by direct summation over the two internal states."""
    (a, b), (c, d) = TOPOS[topo]
    Pa, Pb = jc_mat(pend[a]), jc_mat(pend[b])
    Pc, Pd = jc_mat(pend[c]), jc_mat(pend[d])
    Pv = jc_mat(v)
    xa, xb = patterns[:, a], patterns[:, b]
    xc, xd = patterns[:, c], patterns[:, d]
    tot = np.zeros(len(patterns))
    for sA in range(4):
        left = Pa[sA, xa] * Pb[sA, xb]
        for sB in range(4):
            right = Pc[sB, xc] * Pd[sB, xd]
            tot += 0.25 * left * Pv[sA, sB] * right
    return float(np.dot(counts, np.log(tot)))


def log_prior(pend: np.ndarray, v: float, rate: float) -> float:
    if v <= 0 or np.any(pend <= 0):
        return -math.inf
    return float(5 * math.log(rate) - rate * (pend.sum() + v))


# ------------------------------------------------------------------ simulation

def simulate(rng: np.random.Generator, topo: int, pend: np.ndarray, v: float,
             nsites: int) -> tuple[np.ndarray, np.ndarray]:
    """Simulate an alignment, return (unique patterns, counts)."""
    (a, b), (c, d) = TOPOS[topo]
    Pa, Pb = jc_mat(pend[a]), jc_mat(pend[b])
    Pc, Pd = jc_mat(pend[c]), jc_mat(pend[d])
    Pv = jc_mat(v)
    sA = rng.integers(0, 4, nsites)
    sB = np.array([rng.choice(4, p=Pv[s]) for s in sA])
    cols = np.zeros((nsites, 4), dtype=np.int8)
    for taxon, P, parent in ((a, Pa, sA), (b, Pb, sA), (c, Pc, sB), (d, Pd, sB)):
        cols[:, taxon] = [rng.choice(4, p=P[s]) for s in parent]
    pats, cnts = np.unique(cols, axis=0, return_counts=True)
    return pats.astype(np.int64), cnts.astype(np.float64)


# ---------------------------------------------------------------------- the MH

class Chain:
    def __init__(self, patterns, counts, rng, w, rate=10.0,
                 w_slide=1.0, w_jump=1.0, w_pend=4.0, lock_topology=False):
        self.P, self.C, self.rng = patterns, counts, rng
        self.w, self.rate, self.lock = w, rate, lock_topology
        tot = w_slide + w_jump + w_pend
        self.probs = np.array([w_slide, w_jump, w_pend]) / tot
        self.shares = (w_slide / tot, w_jump / tot, w_pend / tot)
        self.topo = 0
        self.pend = np.full(4, 0.05)
        self.v = 0.05
        self.lp = self._logpost(self.topo, self.pend, self.v)
        self.n_slide_flip = 0
        self.n_jump_flip = 0
        self.n_slide_try = 0
        self.n_jump_try = 0

    def _logpost(self, topo, pend, v):
        pr = log_prior(pend, v, self.rate)
        if pr == -math.inf:
            return -math.inf
        return pr + log_lik(self.P, self.C, topo, pend, v)

    def step(self) -> bool:
        """One iteration. Returns True if the topology changed."""
        kind = self.rng.choice(3, p=self.probs)
        if kind == 0:                                     # wall-crossing slide
            self.n_slide_try += 1
            u = self.rng.uniform(-self.w, self.w)
            vp = self.v + u
            if vp < 0.0:
                if self.lock:
                    return False
                newtopo = [t for t in range(3) if t != self.topo][
                    self.rng.integers(0, 2)]
                vp = -vp
            else:
                newtopo = self.topo
            lp = self._logpost(newtopo, self.pend, vp)
            if lp - self.lp > math.log(self.rng.random()):
                changed = newtopo != self.topo
                self.topo, self.v, self.lp = newtopo, vp, lp
                if changed:
                    self.n_slide_flip += 1
                return changed
            return False
        if kind == 1:                                            # jump (SPR-ish)
            if self.lock:
                return False
            self.n_jump_try += 1
            newtopo = [t for t in range(3) if t != self.topo][
                self.rng.integers(0, 2)]
            lp = self._logpost(newtopo, self.pend, self.v)
            if lp - self.lp > math.log(self.rng.random()):
                self.topo, self.lp = newtopo, lp
                self.n_jump_flip += 1
                return True
            return False
        i = self.rng.integers(0, 4)                              # pendant slide
        cand = self.pend.copy()
        cand[i] += self.rng.uniform(-0.02, 0.02)
        lp = self._logpost(self.topo, cand, self.v)
        if lp - self.lp > math.log(self.rng.random()):
            self.pend, self.lp = cand, lp
        return False


# ------------------------------------------------------------------ the probes

def probe_basin(ch: Chain, nsteps: int, burn: int) -> dict:
    """Run topology-locked to sample the WITHIN-BASIN posterior, and measure
    at each state (a) the tube indicator, (b) the exact per-attempt escape
    probability of the slide move, (c) the jump acceptance probability.

    (b) and (c) together give the TRUE equilibrium escape rate -- the quantity
    `flowOut / pi(S)` the theorem bounds -- without ever leaving the basin.
    """
    rng = ch.rng
    tube = []          # 1{v < w}
    slide_esc = []     # P(this slide attempt leaves the basin | state)
    jump_acc = []      # P(this jump attempt is accepted | state)
    vs = []
    for i in range(nsteps):
        ch.step()
        if i < burn:
            continue
        v = ch.v
        vs.append(v)
        tube.append(1.0 if v < ch.w else 0.0)
        # exact escape probability of one slide attempt from this state:
        # P(u < -v) * E[accept | crossing], the expectation by Monte Carlo
        if v < ch.w:
            # u ~ U(-w, w); crossing means u < -v, so given crossing the new
            # internal length is -(v + u) ~ U(0, w - v)
            pcross = (ch.w - v) / (2.0 * ch.w)
            newv = rng.uniform(0.0, ch.w - v)
            newtopo = [t for t in range(3) if t != ch.topo][rng.integers(0, 2)]
            lp = ch._logpost(newtopo, ch.pend, newv)
            slide_esc.append(pcross * min(1.0, math.exp(min(0.0, lp - ch.lp))))
        else:
            slide_esc.append(0.0)
        newtopo = [t for t in range(3) if t != ch.topo][rng.integers(0, 2)]
        lp = ch._logpost(newtopo, ch.pend, ch.v)
        jump_acc.append(min(1.0, math.exp(min(0.0, lp - ch.lp))))
    return {
        "p_tube": float(np.mean(tube)),
        "slide_escape": float(np.mean(slide_esc)),
        "jump_accept": float(np.mean(jump_acc)),
        "v_samples": np.array(vs),
    }


def measure_free(ch: Chain, nsteps: int, basin: int = 0) -> dict:
    """Run free and measure the equilibrium escape rate.

    The theorem bounds `flowOut(S) / pi(S)` for ONE basin `S`.  Counting every
    topology change in the chain mixes basins: after escaping the dominant
    topology the chain sits in a low-posterior one and bounces straight back,
    which inflates the raw count.  So we also record transitions OUT OF the
    dominant basin divided by the time spent in it, which is exactly the
    quantity bounded.
    """
    changes = 0
    out_of_basin = 0
    in_basin = 0
    for _ in range(nsteps):
        here = ch.topo == basin
        if here:
            in_basin += 1
        if ch.step():
            changes += 1
            if here:
                out_of_basin += 1
    return {"changes": changes, "steps": nsteps,
            "rate": changes / nsteps if nsteps else 0.0,
            "out_of_basin": out_of_basin, "in_basin": in_basin,
            "basin_rate": out_of_basin / in_basin if in_basin else 0.0,
            "slide_flips": ch.n_slide_flip, "jump_flips": ch.n_jump_flip}


# ------------------------------------------------------------------------ main

def run_case(name: str, true_v: float, nsites: int, w: float,
             locked_steps: int, free_steps: int, seed: int,
             w_slide=1.0, w_jump=1.0, w_pend=4.0) -> None:
    rng = np.random.default_rng(seed)
    pend = np.full(4, 0.05)
    pats, cnts = simulate(rng, 0, pend, true_v, nsites)

    print("=" * 74)
    print(f"CASE {name}: true internal branch {true_v}, {nsites} sites, "
          f"window w = {w}")
    print("=" * 74)

    locked = Chain(pats, cnts, np.random.default_rng(seed + 1), w,
                   w_slide=w_slide, w_jump=w_jump, w_pend=w_pend,
                   lock_topology=True)
    pr = probe_basin(locked, locked_steps, locked_steps // 5)
    ws, wj, wo = locked.shares
    vs = pr["v_samples"]
    print(f"\nWithin-basin posterior ({len(vs):,} samples, topology locked)")
    print(f"  internal branch mean            {vs.mean():.5f}")
    print(f"  internal branch  5% / 50% / 95% {np.percentile(vs,5):.5f} / "
          f"{np.percentile(vs,50):.5f} / {np.percentile(vs,95):.5f}")
    print(f"  pi(tube w) = P(branch < w)      {pr['p_tube']:.6g}")
    print(f"\nOperator shares: slide {ws:.3f}, jump {wj:.3f}, pendant {wo:.3f}")

    # --- the theorem's bound
    bound_rate = ws * pr["p_tube"] + wj * pr["jump_accept"]
    # --- the true rate, from exact per-state escape probabilities
    true_rate = ws * pr["slide_escape"] + wj * pr["jump_accept"]
    print(f"\nMeasured ingredients (exact per-state, averaged over the basin)")
    print(f"  E[slide escape per attempt]     {pr['slide_escape']:.6g}")
    print(f"  E[jump accept per attempt] = A  {pr['jump_accept']:.6g}")
    print(f"\nBOUND   rate <= ws*pi(tube) + wj*A   {bound_rate:.6g}"
          f"   -> escape >= {1.0/bound_rate:,.0f} it" if bound_rate > 0 else
          "\nBOUND   rate = 0 -> infinite")
    print(f"TRUE    rate  = ws*E[esc] + wj*A     {true_rate:.6g}"
          f"   -> escape ~ {1.0/true_rate:,.0f} it" if true_rate > 0 else
          "TRUE    rate = 0")

    # --- the free chain
    free = Chain(pats, cnts, np.random.default_rng(seed + 2), w,
                 w_slide=w_slide, w_jump=w_jump, w_pend=w_pend)
    mf = measure_free(free, free_steps)
    print(f"\nFREE CHAIN ({free_steps:,} iterations)")
    print(f"  topology changes                {mf['changes']:,} "
          f"({mf['slide_flips']:,} by slide, {mf['jump_flips']:,} by jump)")
    if mf["changes"] > 0:
        se = math.sqrt(mf["changes"]) / free_steps
        print(f"  raw change rate (all basins)    {mf['rate']:.6g} "
              f"+/- {se:.2g}")
        print(f"  time in dominant basin          {mf['in_basin']:,} it "
              f"({mf['in_basin']/free_steps:.1%})")
        print(f"  escapes OUT of dominant basin   {mf['out_of_basin']:,}")
        if mf["basin_rate"] > 0:
            sb = math.sqrt(mf["out_of_basin"]) / mf["in_basin"]
            print(f"  per-basin rate  flowOut/pi(S)   {mf['basin_rate']:.6g} "
                  f"+/- {sb:.2g}   <-- the quantity the theorem bounds")
            print(f"  per-basin escape time           "
                  f"{1.0/mf['basin_rate']:,.0f} it")
    else:
        print(f"  measured rate                   0  (none observed)")
        print(f"  so escape time > {free_steps:,} it")

    # --- verdict
    print(f"\n--- ASSESSMENT ---")
    if bound_rate > 0 and true_rate > 0:
        print(f"  bound / true rate               {bound_rate/true_rate:.3f}x"
              f"   (theorem requires >= 1)")
        print(f"  {'HOLDS' if bound_rate >= true_rate*0.98 else 'VIOLATED'}"
              f": the bound is an upper bound on the rate")
    if mf["basin_rate"] > 0 and bound_rate > 0:
        r = mf["basin_rate"] / bound_rate
        print(f"  measured / bound rate           {r:.3f}x"
              f"   (theorem requires <= 1)")
        print(f"  {'HOLDS' if r <= 1.05 else 'VIOLATED'}"
              f": the measured rate respects the bound")
        print(f"  conservatism: true escape time is "
              f"{bound_rate/mf['basin_rate']:.2f}x the bound")
        print(f"  (the geometric factor (w-v)/2w contributes ~4x; the rest is")
        print(f"   the acceptance probability on crossing, which the theorem")
        print(f"   deliberately ignores so as to hold for every acceptance rule)")
    elif bound_rate > 0 and mf["in_basin"] > 0:
        print(f"  no escapes in {free_steps:,} it, so the true escape time")
        print(f"  exceeds that; the bound said >= {1.0/bound_rate:,.0f} it.")
        print(f"  CONSISTENT (a lower bound is never refuted by seeing nothing),")
        print(f"  and loose by a factor of at least "
              f"{free_steps * bound_rate:.3g}.")
    print()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--locked-steps", type=int, default=60000)
    ap.add_argument("--free-steps", type=int, default=400000)
    ap.add_argument("--window", type=float, default=0.02)
    ap.add_argument("--seed", type=int, default=20261212)
    ap.add_argument("--quick", action="store_true",
                    help="small run for a smoke test")
    args = ap.parse_args()
    ls, fs = args.locked_steps, args.free_steps
    if args.quick:
        ls, fs = 4000, 20000

    # weak support: short internal branch, few sites -> should mix
    run_case("A (weak support)", true_v=0.004, nsites=150, w=args.window,
             locked_steps=ls, free_steps=fs, seed=args.seed)
    # moderate: measurable escape rate
    run_case("B (moderate)", true_v=0.015, nsites=300, w=args.window,
             locked_steps=ls, free_steps=fs, seed=args.seed + 100)
    # strong support: should be frozen on this budget
    run_case("C (strong support)", true_v=0.12, nsites=2000, w=args.window,
             locked_steps=ls, free_steps=fs, seed=args.seed + 200)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
