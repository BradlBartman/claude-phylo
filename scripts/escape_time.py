#!/usr/bin/env python3
"""
escape_time.py -- how long before your chain can leave its current topology?

Instantiates the lower bound of `ShaliziPhylo.escape_time_ge_of_mixture`
(ShaliziPhylo/TreeSpace.lean) from quantities a finished BEAST or MrBayes run
already reports.

The theorem.  For a sampler whose topology moves are a mixture of

  * a height-crossing *slide* operator of weight `ws`, which can change topology
    only from inside the width-`w` tube around the wall {h_i = h_j} -- the locus
    of a zero-length internal branch -- on a posterior with tube mass
    pi(tube w) <= C * w; and
  * a *jump* operator (SPR / extending SPR / Wilson-Balding) of weight `wj`
    whose one-step escape probability is at most `A`,

the equilibrium escape rate obeys

      rate  <=  ws * C * w  +  wj * A

and the expected number of iterations before the chain can leave its current
topology is at least 1 / rate.  Note pi(S) cancels: you do not need to know the
posterior mass of the basin, which a trapped run cannot estimate anyway.

C is the posterior density of the contested internal branch length at zero.
That is the whole point: topological mixing is governed by the posterior density
of short internal branches.  This script estimates C from branch-length samples.

Honest limits, restated by the script on every run:
  * This is a LOWER bound on escape time -- a hardness certificate.  It tells
    you when a chain cannot mix.  It does not certify that one has mixed.
  * It becomes a two-sided estimate only when the within-topology
    autocorrelation time is short compared with 1/rate (pass --ess to check).
  * `WallRegular` (pi(tube w) <= C * w) is a hypothesis of the theorem, not a
    consequence of it.  Mathlib has no co-area formula, so C is an input you
    measure, not something derived.
  * It says nothing about whether your continuous parameters have mixed.
"""

from __future__ import annotations

import argparse
import math
import sys


# ---------------------------------------------------------------- reading data

def read_column(path: str, column: str | None) -> list[float]:
    """Read one column of numbers from a whitespace/comma/tab-separated file.

    Handles BEAST .log and MrBayes .p files: lines starting with '#' or '['
    are comments, and the first non-comment line may be a header of names.
    `column` is either a name from that header or a 0-based integer index.
    """
    rows: list[list[str]] = []
    header: list[str] | None = None
    with open(path, "r", encoding="utf-8", errors="replace") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#") or line.startswith("["):
                continue
            parts = line.replace(",", "\t").split()
            if header is None:
                try:
                    float(parts[0])
                except ValueError:
                    header = parts
                    continue
            rows.append(parts)

    if not rows:
        raise SystemExit(f"{path}: no data rows found")

    if column is None:
        idx = 0 if header is None else (1 if len(rows[0]) > 1 else 0)
    else:
        try:
            idx = int(column)
        except ValueError:
            if header is None:
                raise SystemExit(
                    f"{path}: --column {column!r} is a name but the file has no header"
                )
            if column not in header:
                raise SystemExit(
                    f"{path}: no column named {column!r}.\n"
                    f"  available: {', '.join(header)}"
                )
            idx = header.index(column)

    out: list[float] = []
    for r in rows:
        if idx < len(r):
            try:
                out.append(float(r[idx]))
            except ValueError:
                pass
    if not out:
        raise SystemExit(f"{path}: column {column!r} held no numbers")
    return out


# ----------------------------------------------- the tube probability pi(tube w)

def _gser(a: float, x: float) -> float:
    gln = math.lgamma(a)
    ap, total, term = a, 1.0 / a, 1.0 / a
    for _ in range(1000):
        ap += 1.0
        term *= x / ap
        total += term
        if abs(term) < abs(total) * 1e-15:
            break
    return total * math.exp(-x + a * math.log(x) - gln)


def _gcf(a: float, x: float) -> float:
    gln = math.lgamma(a)
    tiny = 1e-300
    b, c = x + 1.0 - a, 1.0 / tiny
    d = 1.0 / b if b != 0.0 else 1.0 / tiny
    h = d
    for i in range(1, 1000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < tiny:
            d = tiny
        c = b + an / c
        if abs(c) < tiny:
            c = tiny
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-15:
            break
    return math.exp(-x + a * math.log(x) - gln) * h


def gamma_cdf(x: float, shape: float, scale: float) -> float:
    """Regularized lower incomplete gamma: P(X < x) for X ~ Gamma(shape, scale)."""
    if x <= 0.0 or shape <= 0.0 or scale <= 0.0:
        return 0.0
    z = x / scale
    return _gser(shape, z) if z < shape + 1.0 else 1.0 - _gcf(shape, z)


def fit_gamma(samples: list[float]) -> tuple[float, float]:
    """Method of moments: shape = m^2/v, scale = v/m."""
    xs = [x for x in samples if x > 0.0]
    n = len(xs)
    if n < 2:
        raise SystemExit("too few positive samples to fit a gamma")
    m = sum(xs) / n
    v = sum((x - m) ** 2 for x in xs) / (n - 1)
    if v <= 0.0:
        raise SystemExit("branch lengths have zero variance")
    return (m * m / v, v / m)


def tube_probability_empirical(samples: list[float], w: float
                               ) -> tuple[float, bool, str]:
    """pi(tube w) = P(contested branch < w), straight from the samples.

    This is the quantity the theorem needs; going through a density estimate is
    an unnecessary detour.  When no sample falls below `w` we can only bound it:
    by the rule of three a probability with zero hits in n draws is below 3/n
    with ~95% confidence.  An upper bound on the tube mass is a lower bound on
    escape time, which is the direction we want -- but note the hard limit:
    **from n posterior samples you cannot certify a tube probability below
    3/n**, so this route cannot certify an escape time beyond about n/3
    iterations however frozen the chain really is.
    """
    n = len(samples)
    k = sum(1 for x in samples if x < w)
    if k == 0:
        return (3.0 / n, True,
                f"no sample below w among {n:,}; 95% upper bound by the rule of "
                f"three. From {n:,} samples you cannot certify a tube "
                f"probability below {3.0 / n:.3g}")
    return (k / n, False, f"{k:,} of {n:,} samples below w")


# ------------------------------------------------------------------ the bound

def escape_rate(ws: float, p_tube: float, wj: float, A: float
                ) -> tuple[float, float, float]:
    """(total rate, slide term, jump term) per iteration."""
    slide = ws * p_tube
    jump = wj * A
    return (slide + jump, slide, jump)


def mrbayes_heat(temp: float, chain_id: int) -> float:
    """MrBayes src/mcmc.c: Heat = 1 / (1 + T * (ID - 1)), ID 1-based."""
    return 1.0 / (1.0 + temp * (chain_id - 1))


def fmt_iters(x: float) -> str:
    if x == float("inf"):
        return "infinite (no escape route at all)"
    return f"{x:,.0f}" if x < 1e6 else f"{x:.3g}"


def fmt_time(iters: float, per_sec: float | None) -> str:
    if per_sec is None or per_sec <= 0 or iters == float("inf"):
        return ""
    secs = iters / per_sec
    for unit, size in (("s", 1), ("min", 60), ("h", 3600), ("days", 86400),
                       ("years", 86400 * 365.25)):
        if secs < size * 1000 or unit == "years":
            return f"  (~{secs / size:,.3g} {unit} at {per_sec:g} it/s)"
    return ""


def report(label: str, p_tube: float, ws: float, wj: float, A: float,
           window: float, args) -> float:
    rate, slide, jump = escape_rate(ws, p_tube, wj, A)
    print(f"\n{label}")
    print(f"  tube probability  pi(branch < w)   {p_tube:.6g}")
    print(f"  slide term  ws * pi(tube)          {slide:.6g}")
    print(f"  jump  term  wj * A                 {jump:.6g}")
    print(f"  escape rate per iteration          {rate:.6g}")
    if rate <= 0.0:
        print("  >>> expected iterations to leave: INFINITE")
        return float("inf")
    iters = 1.0 / rate
    print(f"  >>> expected iterations to leave:  AT LEAST "
          f"{fmt_iters(iters)}{fmt_time(iters, args.per_second)}")
    if slide > 0 or jump > 0:
        which = "slide" if slide > jump else "jump"
        frac = max(slide, jump) / rate
        print(f"  dominated by the {which} term ({frac:.0%}): "
              + ("attack the proposal window or the branch posterior"
                 if which == "slide" else
                 "attack the jump acceptance; the window is irrelevant here"))
    return iters


# ------------------------------------------------------------------------ main

def main() -> int:
    ap = argparse.ArgumentParser(
        prog="escape_time.py",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        description=__doc__,
        epilog="""examples:

  # from a BEAST log column holding the contested internal branch length
  python escape_time.py --branch-lengths run.log --column branch.contested \\
      --window 0.005 --slide-weight 15 --jump-weight 3 --other-weight 30 \\
      --jump-accept 1e-9 --generations 100000000 --ess 400

  # from numbers you already have
  python escape_time.py --tube-probability 2e-8 --window 0.005 \\
      --slide-weight 15 --jump-weight 3 --jump-accept 1e-9 --chains 4 --temp 0.1
""")
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--branch-lengths", metavar="FILE",
                     help="posterior samples of the contested internal branch "
                          "length (BEAST .log, MrBayes .p, or plain text)")
    src.add_argument("--tube-probability", type=float, metavar="P",
                     help="give pi(branch < w) directly instead of estimating it")
    ap.add_argument("--column", help="column name or 0-based index in FILE")
    ap.add_argument("--window", type=float, required=True,
                    help="proposal window w of the height-crossing operator, in "
                         "the same units as the branch lengths (BEAST "
                         "subtreeSlide 'size')")
    ap.add_argument("--slide-weight", type=float, default=1.0,
                    help="weight of the height-crossing operator (default 1)")
    ap.add_argument("--jump-weight", type=float, default=0.0,
                    help="weight of the jump operator: SPR / extending SPR / "
                         "Wilson-Balding (default 0)")
    ap.add_argument("--other-weight", type=float, default=0.0,
                    help="total weight of operators that cannot change topology")
    ap.add_argument("--jump-accept", type=float, default=0.0,
                    help="per-attempt probability a jump leaves the current "
                         "basin: an acceptance-rate bound A (default 0)")
    ap.add_argument("--no-extrapolate", action="store_true",
                    help="skip the model-based gamma extrapolation")
    ap.add_argument("--generations", type=float,
                    help="planned or completed run length")
    ap.add_argument("--ess", type=float,
                    help="within-topology ESS of a continuous parameter over "
                         "--generations; tests whether the bound is tight")
    ap.add_argument("--chains", type=int, default=1,
                    help="number of Metropolis-coupled chains (MrBayes Nchains)")
    ap.add_argument("--temp", type=float, default=0.1,
                    help="MrBayes heating parameter Temp (default 0.1)")
    ap.add_argument("--per-second", type=float,
                    help="iterations per second, for wall-clock time")
    args = ap.parse_args()

    print("=" * 72)
    print("Topological escape time: lower bound from ShaliziPhylo.TreeSpace")
    print("  theorem: ShaliziPhylo.escape_time_ge_of_mixture")
    print("=" * 72)

    w = args.window
    wtot = args.slide_weight + args.jump_weight + args.other_weight
    if wtot <= 0:
        raise SystemExit("operator weights sum to zero")
    ws, wj = args.slide_weight / wtot, args.jump_weight / wtot
    print(f"\nOperator shares (of {wtot:g} total weight)")
    print(f"  slide  (height-crossing)           {ws:.4f}")
    print(f"  jump   (SPR / WB)                  {wj:.4f}")
    if args.other_weight:
        print(f"  non-topological                    "
              f"{args.other_weight / wtot:.4f}   (contribute nothing)")
    print(f"\nProposal window w                    {w:.6g}")

    samples = None
    if args.tube_probability is not None:
        p_cert, floored, note = args.tube_probability, False, "supplied directly"
    else:
        samples = read_column(args.branch_lengths, args.column)
        lo, hi = min(samples), max(samples)
        print(f"\nBranch-length samples: {len(samples):,} "
              f"from {args.branch_lengths}")
        print(f"  range [{lo:.4g}, {hi:.4g}]")
        p_cert, floored, note = tube_probability_empirical(samples, w)
    print(f"\n{note}")

    iters_cert = report("CERTIFIED (empirical, distribution-free)",
                        p_cert, ws, wj, args.jump_accept, w, args)

    iters_ext = None
    p_ext = None
    if samples is not None and not args.no_extrapolate:
        shape, scale = fit_gamma(samples)
        p_ext = gamma_cdf(w, shape, scale)
        print(f"\nGamma fit (method of moments): shape {shape:.4g}, "
              f"scale {scale:.4g}")
        if floored:
            print("  The certified figure above is capped by sample size, not by")
            print("  the posterior. Extrapolating the fitted lower tail to w gives")
            print("  a far smaller tube probability -- MODEL-BASED, not a bound:")
        if p_cert > 0 and p_ext > 0 and p_ext < p_cert * 1e-6:
            decades = math.log10(p_cert / p_ext)
            print(f"  WARNING: the fit extrapolates {decades:.0f} orders of")
            print(f"  magnitude below anything the samples can see. Read the")
            print(f"  figure below as 'this route is negligible', NOT as a")
            print(f"  quantity -- no data constrain the tail that far down, and")
            print(f"  a different tail family would give a wildly different")
            print(f"  number. What it does tell you is which term dominates.")
        iters_ext = report("EXTRAPOLATED (gamma tail; model-based, NOT a bound)",
                           p_ext, ws, wj, args.jump_accept, w, args)

    # the tuning ceiling
    p_use = p_cert if p_ext is None else p_ext
    print(f"\nThe tuning ceiling (flowOut_le_wall_mul).")
    print("  The theorem bounds the tube mass by C * w, so the slide term is")
    print("  LINEAR in the window: retuning buys escape linearly and never")
    print("  exponentially. Scaling the window by the theorem's own bound:")
    for mult in (2, 10, 100):
        p2 = min(1.0, p_use * mult)
        r2, _, _ = escape_rate(ws, p2, wj, args.jump_accept)
        print(f"    window x{mult:<4d} -> at least "
              f"{fmt_iters(1.0 / r2) if r2 > 0 else 'infinite'} iterations")
    print("  Linear scaling holds while w stays well below the branch-length")
    print("  scale. Once w approaches the branch itself the tube is the whole")
    print("  basin, and such a proposal is rejected on other grounds anyway --")
    print("  so this table is an optimistic reading of what tuning can do.")

    # tempering
    if args.chains > 1:
        beta = mrbayes_heat(args.temp, args.chains)
        pb = min(1.0, p_use ** beta) if p_use > 0 else 0.0
        rb, _, _ = escape_rate(ws, pb, wj, args.jump_accept)
        print(f"\nMetropolis coupling ({args.chains} chains, Temp={args.temp:g}).")
        print(f"  MrBayes Heat = 1/(1 + T*(ID-1)); hottest beta = {beta:.4f}")
        print(f"  tube probability {p_use:.4g} -> {pb:.4g}  "
              f"(assumes the exponential regime)")
        if rb > 0:
            print(f"  hottest chain: at least {fmt_iters(1.0 / rb)} iterations")
        print("  That is the HOTTEST chain; you sample the cold one, and swaps")
        print("  must still propagate down the ladder, so treat it as optimistic.")
        print("  Tempering scales the barrier exponent by beta "
              "(MCMC.trapping_tempered); it does not remove it.")

    # tightness
    iters_use = iters_ext if iters_ext is not None else iters_cert
    if args.ess and args.generations and args.ess > 0:
        k = args.generations / args.ess
        print(f"\nIs this two-sided? (surv_le_pow_block)")
        print(f"  within-topology autocorrelation time k = {k:,.0f} iterations")
        if iters_use != float("inf") and iters_use < k:
            print(f"  The chain leaves a basin faster than it decorrelates within")
            print(f"  one, so there is no barrier here and the block framing does")
            print(f"  not apply. Topology is not the bottleneck at this node.")
        elif iters_use != float("inf") and k < 0.1 * iters_use:
            print(f"  k is short compared with {fmt_iters(iters_use)}: the heights")
            print("  and parameters re-equilibrate between escape attempts, so the")
            print("  bound is TIGHT -- expect escape ON THE ORDER OF that figure,")
            print("  not merely at least it.")
        else:
            print(f"  k is NOT short compared with {fmt_iters(iters_use)}: only the")
            print("  lower bound holds. The continuous coordinates have not")
            print("  re-equilibrated between attempts. Improving them (HMC, better")
            print("  operators) makes this bound TIGHT rather than beating it.")

    # verdict
    if args.generations:
        for lbl, it in (("certified", iters_cert), ("extrapolated", iters_ext)):
            if it is None:
                continue
            exp = args.generations / it if it != float("inf") else 0.0
            print(f"\nAgainst {args.generations:,.0f} iterations ({lbl}): "
                  f"at most {exp:.4g} basin escapes")
            if exp < 0.1:
                print("  VERDICT: topologically frozen. The run cannot be sampling")
                print("  the topology posterior at this node; the support value it")
                print("  reports reflects its starting basin, not the posterior.")
            elif exp < 10:
                print("  VERDICT: marginal -- too few crossings to trust the")
                print("  topology marginal at this node.")
            else:
                print("  VERDICT: no obstruction detected at this node. Not a")
                print("  certificate of convergence.")

    print(f"\n{'-' * 72}")
    print("What this is and is not:")
    print("  * A LOWER bound on escape time: a hardness certificate. It can show")
    print("    a chain is stuck. It cannot show one has converged.")
    print("  * pi(S) cancels, so no estimate of the basin's posterior mass is")
    print("    needed -- which matters, since a trapped run cannot provide one.")
    print("  * From n posterior samples you cannot CERTIFY a tube probability")
    print("    below 3/n, so the certified bound saturates near n/3 iterations.")
    print("    The gamma extrapolation goes further but is model-based.")
    print("  * pi(tube w) <= C * w is a HYPOTHESIS of the theorem, not a result.")
    print("  * Silent on whether your continuous parameters have mixed.")
    print(f"{'-' * 72}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
