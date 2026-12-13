"""Generate data in the two regimes that bracket phylogenetic MCMC convergence.

Mossel & Vigoda (Ann. Appl. Probab. 16 (2006) 2215-2234), Theorem 1: data from a
mixture of two 5-taxon trees, leaf edges with mutation probability a^2 and
internal edges a, makes the Metropolis NNI/SPR/TBR chains mix in time at least
c*exp(c*N).  Their trees are T1 = ((1,2),3),(4,5) and T2 = ((1,5),3),(2,4).
At n = 5 the NNI, SPR and TBR move sets coincide, which is why one theorem
covers all three.

Stefankovic & Vigoda (SIAM J. Discrete Math. 25 (2011) 1194-1211), Theorem 1.1:
homogeneous data from a single tree with short branches makes the HEAT BATH SPR
chain mix in time at most 50n.

Both assume short branches.  MrBayes implements Metropolis topology moves, so it
sits on the Mossel-Vigoda side of the operator distinction.  This script emits
both datasets so the two regimes can be run through the same sampler.

CFN / 2-state symmetric model: an edge with mutation probability p flips the
state with probability p.  Emitted as NEXUS restriction (binary) data.
"""
import random, sys, os

# Each tree: internal nodes u, v, w.  Leaf edges are "leaf", internal "int".
# T1: u=(1,2), v=(u,3), w=(4,5), edge v-w
# T2: u=(1,5), v=(u,3), w=(2,4), edge v-w
TREES = {
    "T1": {"u": [1, 2], "w": [4, 5], "v_leaf": 3},
    "T2": {"u": [1, 5], "w": [2, 4], "v_leaf": 3},
}
NEWICK = {
    "T1": "((t1,t2),t3,(t4,t5))",
    "T2": "((t1,t5),t3,(t2,t4))",
}

def simulate_site(spec, leaf_p, int_p, rng):
    """One CFN character. Root at v; propagate to u, w, and the leaves."""
    def flip(state, p):
        return 1 - state if rng.random() < p else state
    v = rng.randint(0, 1)
    u = flip(v, int_p)          # internal edge u-v
    w = flip(v, int_p)          # internal edge v-w
    out = {}
    out[spec["v_leaf"]] = flip(v, leaf_p)
    for leaf in spec["u"]:
        out[leaf] = flip(u, leaf_p)
    for leaf in spec["w"]:
        out[leaf] = flip(w, leaf_p)
    return [out[i] for i in range(1, 6)]

def write_nexus(path, chars, label):
    n = len(chars)
    cols = ["".join(str(c[i]) for c in chars) for i in range(5)]
    with open(path, "w") as f:
        f.write("#NEXUS\n\n[ %s ]\n\nbegin data;\n" % label)
        f.write("  dimensions ntax=5 nchar=%d;\n" % n)
        f.write("  format datatype=restriction missing=? gap=-;\n  matrix\n")
        for i, s in enumerate(cols, start=1):
            f.write("    t%-4s %s\n" % (i, s))
        f.write("  ;\nend;\n")

def main():
    outdir = sys.argv[1]
    a = float(sys.argv[2]) if len(sys.argv) > 2 else 0.10
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 20261213
    os.makedirs(outdir, exist_ok=True)
    leaf_p, int_p = a * a, a
    rng = random.Random(seed)

    print(f"a = {a}   leaf mutation prob = {leaf_p}   internal = {int_p}   N = {N}")
    print(f"T1 = {NEWICK['T1']}")
    print(f"T2 = {NEWICK['T2']}")
    print()

    # Mossel-Vigoda regime: half the characters from each tree.
    mix = []
    for k in range(N):
        which = "T1" if k % 2 == 0 else "T2"
        mix.append(simulate_site(TREES[which], leaf_p, int_p, rng))
    write_nexus(os.path.join(outdir, "mv_mixture.nex"), mix,
                f"Mossel-Vigoda mixture 0.5*T1 + 0.5*T2, a={a}, N={N}")

    # Stefankovic-Vigoda regime: all characters from T1.
    homo = [simulate_site(TREES["T1"], leaf_p, int_p, rng) for _ in range(N)]
    write_nexus(os.path.join(outdir, "sv_homogeneous.nex"), homo,
                f"Stefankovic-Vigoda homogeneous T1, a={a}, N={N}")

    # How often is a character constant?  SV need "likely only one mutation".
    for name, data in (("mixture", mix), ("homogeneous", homo)):
        const = sum(1 for c in data if len(set(c)) == 1)
        singles = sum(1 for c in data if sum(c) in (1, 4))
        print(f"{name:12s}: {100*const/len(data):5.1f}% constant, "
              f"{100*singles/len(data):5.1f}% singleton (one taxon differs)")

if __name__ == "__main__":
    main()
