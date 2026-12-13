"""Search for a PURE distribution on which all topology move sets are slow.

Stefankovic & Vigoda (SIAM J. Discrete Math. 25 (2011) 1194-1211), section 4, ask
whether there is a pure distribution -- a SINGLE generating tree, as opposed to
Mossel & Vigoda's mixture of two -- for which Markov chains based on NNI, SPR and
TBR are all torpidly mixing.  They suggest simulation could find one.

Design constraints this imposes.

* n >= 6.  Mossel & Vigoda note the NNI, SPR and TBR move sets COINCIDE for fewer
  than six leaves, so nothing below n = 6 can separate them.

* The posterior must have real mass on two or more topologies separated by a
  barrier growing with N.  That needs the competing topologies to be EXACTLY TIED
  at the KL projection: if one is better per site, more data makes it win and the
  posterior goes unimodal.  Symmetry is the way to force the tie -- if the
  generating distribution is invariant under a taxon permutation sigma mapping
  topology A to a distinct B, then A and B have identical expected log-likelihood.

* "Pure" is taken strictly: one tree, one rate matrix, one set of branch lengths,
  i.i.d. characters.  No mixture over rates or trees, so the generating
  distribution is exactly of the form Stefankovic & Vigoda assume.

Two branch-length regimes are swept:

  regime A -- every branch in (alpha_min * eps, eps) with alpha_min bounded away
    from 0.  This is INSIDE the hypotheses of their Theorem 1.1, which guarantees
    heat bath SPR mixes in 50n.  Slowness for Metropolis here would show their
    result is operator-specific, the case they call "especially intriguing".

  regime B -- short internal branches, moderate external ones.  This violates
    their bounded-ratio condition (alpha_min -> 0) and approaches the star tree,
    where the posterior is known to behave badly.
"""
import math, random, os, sys, itertools, json

# ---------------------------------------------------------------- trees

def snowflake6():
    """Unrooted 6-taxon tree with three cherries on a central node.

    Automorphism group of order 48: it permutes the three cherries and swaps
    within each.  Any topology not fixed by that group lies in an orbit of tied
    topologies, which is the point of using it.
    """
    # internal nodes: c (centre), a, b, d (cherry nodes)
    return {
        "name": "snowflake",
        "newick": "((t1,t2),(t3,t4),(t5,t6))",
        "edges": [("c", "a", "int"), ("c", "b", "int"), ("c", "d", "int"),
                  ("a", 1, "ext"), ("a", 2, "ext"),
                  ("b", 3, "ext"), ("b", 4, "ext"),
                  ("d", 5, "ext"), ("d", 6, "ext")],
        "root": "c",
    }

def caterpillar6():
    """Unrooted 6-taxon caterpillar. Automorphism group of order 4 only."""
    return {
        "name": "caterpillar",
        "newick": "((t1,t2),t3,((t4,t5),t6))",
        "edges": [("u", "v", "int"), ("v", "w", "int"), ("w", "x", "int"),
                  ("u", 1, "ext"), ("u", 2, "ext"), ("v", 3, "ext"),
                  ("x", 4, "ext"), ("x", 5, "ext"), ("w", 6, "ext")],
        "root": "v",
    }

TREES = {"snowflake": snowflake6, "caterpillar": caterpillar6}

# ---------------------------------------------------------------- simulation

def jc_change_prob(t):
    """JC69: probability the state differs after branch length t."""
    return 0.75 * (1.0 - math.exp(-4.0 * t / 3.0))

def simulate(tree, t_int, t_ext, N, rng):
    """N i.i.d. characters under JC on one tree with one set of branch lengths."""
    edges = tree["edges"]
    root = tree["root"]
    # adjacency for a traversal from the root
    adj = {}
    for x, y, kind in edges:
        adj.setdefault(x, []).append((y, kind))
        adj.setdefault(y, []).append((x, kind))
    order = []           # (parent, child, length) in BFS order
    seen = {root}
    queue = [root]
    while queue:
        node = queue.pop(0)
        for nb, kind in adj[node]:
            if nb in seen:
                continue
            seen.add(nb)
            order.append((node, nb, t_int if kind == "int" else t_ext))
            queue.append(nb)
    chars = []
    for _ in range(N):
        state = {root: rng.randrange(4)}
        for parent, child, t in order:
            s = state[parent]
            if rng.random() < jc_change_prob(t):
                s = (s + 1 + rng.randrange(3)) % 4
            state[child] = s
        chars.append([state[i] for i in range(1, 7)])
    return chars

def write_nexus(path, chars, label):
    bases = "ACGT"
    cols = ["".join(bases[c[i]] for c in chars) for i in range(6)]
    with open(path, "w") as f:
        f.write("#NEXUS\n\n[ %s ]\n\nbegin data;\n" % label)
        f.write("  dimensions ntax=6 nchar=%d;\n" % len(chars))
        f.write("  format datatype=dna missing=? gap=-;\n  matrix\n")
        for i, s in enumerate(cols, start=1):
            f.write("    t%-4s %s\n" % (i, s))
        f.write("  ;\nend;\n")

# -------------------------------------------- starting topologies for the chain

def start_topologies(bl):
    """Six 6-taxon topologies, pairwise distinct, used as chain start points.

    Includes the snowflake, caterpillars with different cherry choices, and trees
    related by a symmetry of the snowflake so that tied competitors are among the
    starts.
    """
    b = "%.6f" % bl
    def L(*xs):
        return [("t%d" % x) for x in xs]
    specs = {
        "snow123456": "((t1:B,t2:B):B,(t3:B,t4:B):B,(t5:B,t6:B):B)",
        "snow135246": "((t1:B,t3:B):B,(t5:B,t2:B):B,(t4:B,t6:B):B)",
        "snow142536": "((t1:B,t4:B):B,(t2:B,t5:B):B,(t3:B,t6:B):B)",
        "cat123456":  "((t1:B,t2:B):B,t3:B,((t4:B,t5:B):B,t6:B):B)",
        "cat214365":  "((t2:B,t1:B):B,t4:B,((t3:B,t6:B):B,t5:B):B)",
        "cat162534":  "((t1:B,t6:B):B,t2:B,((t5:B,t3:B):B,t4:B):B)",
    }
    return {k: v.replace("B", b) for k, v in specs.items()}

# ---------------------------------------------------------------- config sweep

def configs():
    """(tree, regime, t_int, t_ext) to try."""
    out = []
    # regime A: all branches short, ratio bounded (inside SV Theorem 1.1)
    for eps in (0.02, 0.05, 0.10):
        for ratio in (1.0, 0.5):
            out.append(("snowflake", "A", eps * ratio, eps))
            out.append(("caterpillar", "A", eps * ratio, eps))
    # regime B: short internal, moderate external (outside their ratio condition)
    for t_ext in (0.10, 0.30):
        for t_int in (0.001, 0.005):
            out.append(("snowflake", "B", t_int, t_ext))
            out.append(("caterpillar", "B", t_int, t_ext))
    return out

def main():
    outdir = sys.argv[1]
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    ngen = int(sys.argv[3]) if len(sys.argv) > 3 else 1000000
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 20261213
    os.makedirs(outdir, exist_ok=True)
    rng = random.Random(seed)

    starts = start_topologies(0.05)
    with open(os.path.join(outdir, "starts.nex"), "w") as f:
        f.write("#NEXUS\nbegin trees;\n")
        for name, nw in starts.items():
            f.write("  tree %s = %s;\n" % (name, nw))
        f.write("end;\n")

    manifest = []
    for k, (tname, regime, t_int, t_ext) in enumerate(configs()):
        tree = TREES[tname]()
        tag = "c%02d" % k
        chars = simulate(tree, t_int, t_ext, N, rng)
        label = (f"PURE {tname} regime {regime} t_int={t_int} t_ext={t_ext} "
                 f"N={N} -- generating topology {tree['newick']}")
        write_nexus(os.path.join(outdir, tag + ".nex"), chars, label)
        const = sum(1 for c in chars if len(set(c)) == 1)
        for sname in starts:
            with open(os.path.join(outdir, f"{tag}_{sname}.mb"), "w") as f:
                f.write(f"""begin mrbayes;
  set autoclose=yes nowarn=yes;
  execute {tag}.nex;
  execute starts.nex;
  lset nst=1 rates=equal;
  prset brlenspr=unconstrained:exp(10.0);
  mcmcp ngen={ngen} nchains=1 nruns=1 samplefreq=100 printfreq={ngen} diagnfreq={ngen} filename={tag}_{sname};
  startvals tau={sname} v={sname};
  mcmc;
  sumt filename={tag}_{sname} burnin={ngen//400};
end;
""")
        manifest.append({"tag": tag, "tree": tname, "regime": regime,
                         "t_int": t_int, "t_ext": t_ext, "N": N, "ngen": ngen,
                         "generating": tree["newick"],
                         "pct_constant": round(100.0 * const / N, 1),
                         "starts": list(starts)})
        print(f"{tag}  {tname:11s} regime {regime}  t_int={t_int:<6} t_ext={t_ext:<5} "
              f"{100.0*const/N:5.1f}% constant")
    with open(os.path.join(outdir, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=1)
    print(f"\n{len(manifest)} configs x {len(starts)} starts = "
          f"{len(manifest)*len(starts)} MrBayes runs")

if __name__ == "__main__":
    main()
