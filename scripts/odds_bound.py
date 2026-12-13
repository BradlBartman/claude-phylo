"""Check the odds-form integration bound against Redelings & Suchard (2005), Table 2.

`tvDist_tilt_le_tanh` bounds how far integrating over alignments can move a clade
probability by `tanh(omega/4)`, where `exp(omega)` is the range of the tilt weight.
That is the worst case over all baseline probabilities, attained only at
`p = 1/(1 + exp(omega/2))`.  Real analyses have `omega` of several nats, where
`tanh(omega/4)` is so close to 1 that it permits any clade to reach certainty --
it forbids nothing.  `tilt_le_of_odds` says instead that the *odds* move by at
most `exp(omega)`, which stays informative at any `omega`.

Note on what can and cannot be tested here.  An observed shift for a single clade
gives only a LOWER bound on omega, since omega is the global range of the weight.
So one row of the table cannot be used to predict another: calibrating on a
non-maximal row under-estimates omega and the "prediction" fails for a reason
that has nothing to do with the theorem.  What the table can establish is a lower
bound on omega, and then whether the bound is informative at that omega.
"""
import math

# Table 2: posterior probability under a fixed ClustalW alignment, and under
# joint estimation of alignment and tree.
ROWS = [
    ("partition EC,HS|HA,PW,SA", 0.553, 0.998),
    ("MAP topology ((EC,HS),(SA,(PW,HA)))", 0.308, 0.996),
]

def logit(p):
    return math.log(p / (1.0 - p))

def odds_up(p, omega):
    """Largest posterior reachable from baseline p under log-odds budget omega."""
    e = math.exp(omega)
    return p * e / (p * e + 1.0 - p)

print("Redelings & Suchard (2005), Table 2 -- 5 taxa, joint vs fixed alignment")
print()
print(f"{'quantity':38s} {'fixed':>7s} {'joint':>7s} {'|move|':>7s} {'log-odds shift':>15s}")
for name, p0, p1 in ROWS:
    print(f"{name:38s} {p0:7.3f} {p1:7.3f} {abs(p1-p0):7.3f} {logit(p1)-logit(p0):15.3f}")

omega = max(logit(p1) - logit(p0) for _, p0, p1 in ROWS)
print()
print(f"Largest observed shift => omega >= {omega:.3f} nat "
      f"({omega/math.log(10):.3f} on log10 odds).")
print()

# 1. Consistency of every row at that omega.
print("1. Both rows at omega = %.3f:" % omega)
for name, p0, p1 in ROWS:
    cap = odds_up(p0, omega)
    print(f"   {name:38s} observed {p1:.4f}  cap {cap:.4f}  "
          f"{'ok' if p1 <= cap + 1e-9 else 'VIOLATED'}")
print()

# 2. Where the two bounds differ: the odds bound still forbids things.
print("2. What each bound permits at omega = %.3f, by baseline probability:" % omega)
print(f"   {'baseline':>9s} {'odds cap':>9s} {'tanh cap':>9s}")
tanh_allow = math.tanh(omega / 4.0)
for p0 in (0.01, 0.05, 0.10, 0.308, 0.50, 0.553, 0.90):
    oc = odds_up(p0, omega)
    tc = min(1.0, p0 + tanh_allow)
    print(f"   {p0:9.3f} {oc:9.4f} {tc:9.4f}"
          + ("   <- tanh permits certainty" if tc >= 0.9999 else ""))
print()
print(f"   tanh allowance is {tanh_allow:.4f}, so the tanh bound permits certainty for")
print(f"   every baseline above {1-tanh_allow:.4f}.  The odds bound never permits")
print("   certainty from a baseline below 1, and is the one to quote.")
print()

# 3. Where they coincide.
worst_p = 1.0 / (1.0 + math.exp(omega / 2.0))
print(f"3. The tanh bound is attained only at baseline p = {worst_p:.4f}, where both")
print(f"   give a move of {tanh_allow:.4f}.  Elsewhere the odds bound is strictly sharper.")
