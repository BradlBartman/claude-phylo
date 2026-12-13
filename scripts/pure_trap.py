"""Search for a trapping local optimum under a PURE distribution, per operator.

Refines scripts/pure_search.py after two realisations.

1. With a CORRECTLY SPECIFIED model and a pure (single-tree) generating
   distribution, the posterior converges to a point mass on the generating tree,
   so a genuinely bimodal posterior is not available.  But torpid mixing is
   defined as T_mix = max over STARTING states of the time to approach
   stationarity, so it needs only ONE bad start: a topology that is a deep local
   optimum of the posterior and from which the chain cannot escape.  That is the
   target here, and it is what Stefankovic & Vigoda's question actually requires.

2. They ask whether chains based on NNI, SPR and TBR are ALL slow.  That has to
   be tested per operator, so each run here uses exactly one topology move, set
   via MrBayes `propset`, with every other topology move switched off.

Ruggedness is sought from heterogeneous branch lengths -- long external branches
separated by short internal ones, the Felsenstein-zone geometry -- on 8 taxa,
where the topology space has 10,395 trees and leaves room for local optima that
6 taxa do not.  The model analysed is JC with equal rates, which is exactly the
generating model, so any trapping found is a property of the pure landscape and
not of misspecification.
"""
import math, random, os, sys, json

NTAX = 8

# ------------------------------------------------------- generating tree

def caterpillar8():
    """Unrooted 8-taxon caterpillar: cherries (1,2) and (7,8) on a spine."""
    return {
        "name": "cat8",
        "internal": [("i1", "i2"), ("i2", "i3"), ("i3", "i4"), ("i4", "i5"),
                     ("i5", "i6")],
        "leafedge": {1: "i1", 2: "i1", 3: "i2", 4: "i3", 5: "i4", 6: "i5",
                     7: "i6", 8: "i6"},
        "root": "i3",
    }

def balanced8():
    """Unrooted 8-taxon balanced tree: ((1,2),(3,4)) | ((5,6),(7,8))."""
    return {
        "name": "bal8",
        "internal": [("a", "u"), ("b", "u"), ("u", "v"), ("c", "v"), ("d", "v")],
        "leafedge": {1: "a", 2: "a", 3: "b", 4: "b", 5: "c", 6: "c",
                     7: "d", 8: "d"},
        "root": "u",
    }

GEN = {"cat8": caterpillar8, "bal8": balanced8}

def build_edges(tree, t_int, t_long, t_short, long_taxa):
    edges = [(x, y, t_int) for x, y in tree["internal"]]
    for leaf, parent in tree["leafedge"].items():
        edges.append((parent, leaf, t_long if leaf in long_taxa else t_short))
    return edges

# ------------------------------------------------------- simulation

def jc_change_prob(t):
    return 0.75 * (1.0 - math.exp(-4.0 * t / 3.0))

def simulate(edges, root, N, rng):
    adj = {}
    for x, y, t in edges:
        adj.setdefault(x, []).append((y, t))
        adj.setdefault(y, []).append((x, t))
    order, seen, queue = [], {root}, [root]
    while queue:
        node = queue.pop(0)
        for nb, t in adj[node]:
            if nb in seen:
                continue
            seen.add(nb)
            order.append((node, nb, t))
            queue.append(nb)
    chars = []
    for _ in range(N):
        st = {root: rng.randrange(4)}
        for p, c, t in order:
            s = st[p]
            if rng.random() < jc_change_prob(t):
                s = (s + 1 + rng.randrange(3)) % 4
            st[c] = s
        chars.append([st[i] for i in range(1, NTAX + 1)])
    return chars

def write_nexus(path, chars, label):
    bases = "ACGT"
    cols = ["".join(bases[c[i]] for c in chars) for i in range(NTAX)]
    with open(path, "w") as f:
        f.write("#NEXUS\n\n[ %s ]\n\nbegin data;\n" % label)
        f.write("  dimensions ntax=%d nchar=%d;\n" % (NTAX, len(chars)))
        f.write("  format datatype=dna missing=? gap=-;\n  matrix\n")
        for i, s in enumerate(cols, start=1):
            f.write("    t%-4s %s\n" % (i, s))
        f.write("  ;\nend;\n")

# ------------------------------------------------------- random topologies

def random_newick(rng, bl):
    """Random unrooted binary topology on NTAX leaves, by sequential insertion."""
    # represent as nested tuples, then emit with a basal trifurcation
    leaves = list(range(1, NTAX + 1))
    rng.shuffle(leaves)
    tree = (leaves[0], leaves[1], leaves[2])      # basal trifurcation
    def insert(node, target, newleaf):
        if node == target:
            return (node, newleaf)
        if isinstance(node, tuple):
            return tuple(insert(c, target, newleaf) for c in node)
        return node
    def collect(node, acc):
        if isinstance(node, tuple):
            for c in node:
                collect(c, acc)
        else:
            acc.append(node)
        return acc
    def subnodes(node, acc):
        if isinstance(node, tuple):
            for c in node:
                acc.append(c)
                subnodes(c, acc)
        return acc
    for leaf in leaves[3:]:
        cands = subnodes(tree, [])
        target = rng.choice(cands)
        tree = insert(tree, target, leaf)
    def emit(node):
        if isinstance(node, tuple):
            return "(" + ",".join(emit(c) for c in node) + "):%.5f" % bl
        return "t%d:%.5f" % (node, bl)
    return "(" + ",".join(emit(c) for c in tree) + ")"

def gen_newick(tree, bl):
    """Newick for a generating tree shape, all branches length bl."""
    adj = {}
    for x, y in tree["internal"]:
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)
    for leaf, parent in tree["leafedge"].items():
        adj.setdefault(parent, []).append(leaf)
    root = tree["root"]
    def emit(node, parent):
        if isinstance(node, int):
            return "t%d:%.5f" % (node, bl)
        kids = [c for c in adj[node] if c != parent]
        return "(" + ",".join(emit(c, node) for c in kids) + "):%.5f" % bl
    kids = adj[root]
    return "(" + ",".join(emit(c, root) for c in kids) + ")"

# ------------------------------------------------------- operator settings

# One topology move at a time; all others zeroed.  MrBayes names them as below.
TOPO_MOVES = ["ExtSPR(Tau,V)", "ExtTBR(Tau,V)", "NNI(Tau,V)",
              "ParsSPR(Tau,V)", "ParsTBR(Tau,V)"]
OPERATORS = {"nni": "NNI(Tau,V)", "spr": "ExtSPR(Tau,V)", "tbr": "ExtTBR(Tau,V)"}

def propset_block(active):
    lines = []
    for mv in TOPO_MOVES:
        p = 40 if mv == active else 0
        lines.append("  propset %s$prob=%d;" % (mv, p))
    return "\n".join(lines)

# ------------------------------------------------------- sweep

def configs():
    out = []
    for shape in ("cat8", "bal8"):
        for t_int in (0.01, 0.02):
            for t_long, t_short in ((0.60, 0.02), (1.00, 0.02), (0.40, 0.05)):
                for pattern in ("alt", "ends"):
                    long_taxa = {1, 4, 6, 8} if pattern == "alt" else {1, 2, 7, 8}
                    out.append((shape, t_int, t_long, t_short, long_taxa, pattern))
    return out

def main():
    outdir = sys.argv[1]
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
    ngen = int(sys.argv[3]) if len(sys.argv) > 3 else 2000000
    nstart = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 77001
    os.makedirs(outdir, exist_ok=True)
    rng = random.Random(seed)

    manifest = []
    for k, (shape, t_int, t_long, t_short, long_taxa, pattern) in enumerate(configs()):
        tree = GEN[shape]()
        tag = "p%02d" % k
        edges = build_edges(tree, t_int, t_long, t_short, long_taxa)
        chars = simulate(edges, tree["root"], N, rng)
        write_nexus(os.path.join(outdir, tag + ".nex"), chars,
                    f"PURE {shape} t_int={t_int} t_long={t_long} t_short={t_short} "
                    f"long={sorted(long_taxa)} N={N}")
        # starts: the generating topology, plus random distant ones
        starts = {"gen": gen_newick(tree, 0.05)}
        for j in range(nstart):
            starts["rnd%d" % j] = random_newick(rng, 0.05)
        with open(os.path.join(outdir, tag + "_starts.nex"), "w") as f:
            f.write("#NEXUS\nbegin trees;\n")
            for nm, nw in starts.items():
                f.write("  tree %s = %s;\n" % (nm, nw))
            f.write("end;\n")
        for opname, mv in OPERATORS.items():
            for sname in starts:
                run = f"{tag}_{opname}_{sname}"
                with open(os.path.join(outdir, run + ".mb"), "w") as f:
                    f.write(f"""begin mrbayes;
  set autoclose=yes nowarn=yes;
  execute {tag}.nex;
  execute {tag}_starts.nex;
  lset nst=1 rates=equal;
  prset brlenspr=unconstrained:exp(10.0);
  mcmcp ngen={ngen} nchains=1 nruns=1 samplefreq=200 printfreq={ngen} diagnfreq={ngen} filename={run};
{propset_block(mv)}
  startvals tau={sname} v={sname};
  mcmc;
  sumt filename={run} burnin={ngen//1000};
end;
""")
        manifest.append({"tag": tag, "shape": shape, "t_int": t_int,
                         "t_long": t_long, "t_short": t_short,
                         "long_taxa": sorted(long_taxa), "pattern": pattern,
                         "N": N, "ngen": ngen,
                         "generating_newick": starts["gen"],
                         "starts": list(starts),
                         "operators": list(OPERATORS)})
        print(f"{tag}  {shape}  t_int={t_int:<5} long={t_long:<4} short={t_short:<5} "
              f"{pattern:5s} long_taxa={sorted(long_taxa)}")
    with open(os.path.join(outdir, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=1)
    nruns = len(manifest) * len(OPERATORS) * (nstart + 1)
    print(f"\n{len(manifest)} configs x {len(OPERATORS)} operators x {nstart+1} starts "
          f"= {nruns} runs")

if __name__ == "__main__":
    main()
