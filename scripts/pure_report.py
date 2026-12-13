"""Collect a pure_trap.py / pure_search.py sweep and flag trapping.

A config/operator pair is evidence for torpid mixing from a pure distribution if
chains started at different topologies end up asserting DIFFERENT topologies with
high posterior probability, and the active topology operator has an acceptance
rate consistent with zero.  Agreement on the generating tree is the opposite:
healthy mixing.
"""
import json, os, re, sys, glob, collections

# ------------------------------------------------------- newick -> splits

def parse_newick(nw):
    """Return the nested leaf-set structure of a newick string."""
    nw = re.sub(r'\[[^\]]*\]', '', nw)          # strip [&R] and node annotations
    nw = re.sub(r':[0-9.eE+-]+', '', nw)
    nw = re.sub(r'\s+', '', nw).strip().rstrip(';')
    pos = 0
    def parse():
        nonlocal pos
        if nw[pos] == '(':
            pos += 1
            kids = []
            while True:
                kids.append(parse())
                if nw[pos] == ',':
                    pos += 1
                elif nw[pos] == ')':
                    pos += 1
                    break
            return kids
        m = re.match(r'[A-Za-z0-9_]+', nw[pos:])
        tok = m.group(0)
        pos += len(tok)
        return tok
    return parse()

def splits(nw, ntax):
    """Canonical frozenset of nontrivial bipartitions of a newick topology."""
    out = set()
    def leaves(node):
        if isinstance(node, str):
            return {re.sub(r'^t', '', node)}
        s = set()
        for c in node:
            s |= leaves(c)
        return s
    def walk(node):
        if isinstance(node, str):
            return {re.sub(r'^t', '', node)}
        s = set()
        for c in node:
            cs = walk(c)
            s |= cs
        if 2 <= len(s) <= ntax - 2:
            comp = {str(i) for i in range(1, ntax + 1)} - s
            out.add(frozenset(min(s, comp, key=lambda z: (len(z), sorted(z)))))
        return s
    walk(parse_newick(nw))
    return frozenset(out)

# ------------------------------------------------------- readers

def top_tree(trprobs, ntax):
    """(splits, pp) of the highest-probability topology, or None."""
    best = None
    with open(trprobs) as f:
        for line in f:
            m = re.match(r'\s*tree tree_\d+ \[p = ([0-9.]+).*?\] = (?:\[[^\]]*\] )?(.*);', line)
            if m:
                pp = float(m.group(1))
                if best is None or pp > best[1]:
                    best = (splits(m.group(2), ntax), pp)
    return best

def acc_rate(log, movename):
    """Acceptance rate (%) of the named move, from the acceptance-rate table."""
    txt = open(log, errors="ignore").read()
    blk = re.search(r'Acceptance rates for the moves:(.*?)\n\n', txt, re.S)
    if not blk:
        return None
    key = movename.split('(')[0]
    for line in blk.group(1).splitlines():
        if key + '(' in line:
            m = re.search(r'([0-9.]+) %', line)
            if m:
                return float(m.group(1))
    return None

def tfile_stats(tfile, ntax):
    prev, changes, n = None, 0, 0
    seen = set()
    with open(tfile, errors="ignore") as f:
        for line in f:
            m = re.match(r'\s*tree gen\.\d+ = (.*);', line)
            if not m:
                continue
            n += 1
            s = splits(m.group(1), ntax)
            seen.add(s)
            if prev is not None and s != prev:
                changes += 1
            prev = s
    return n, len(seen), changes

# ------------------------------------------------------- main

MOVE = {"nni": "NNI(Tau,V)", "spr": "ExtSPR(Tau,V)", "tbr": "ExtTBR(Tau,V)",
        "all": "ExtSPR(Tau,V)"}

def normalize(cfg):
    """Accept manifests from either pure_trap.py or pure_search.py."""
    if "operators" in cfg:
        return cfg
    return {**cfg,
            "shape": cfg.get("tree", "?"),
            "t_long": cfg.get("t_ext", 0),
            "pattern": cfg.get("regime", "?"),
            "generating_newick": cfg.get("generating", ""),
            "operators": ["all"]}

def main():
    d = sys.argv[1]
    ntax = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    man = json.load(open(os.path.join(d, "manifest.json")))
    print(f"{'config':6s} {'shape':5s} {'int':>5s} {'long':>5s} {'pat':5s} "
          f"{'op':4s} {'start':5s} {'PP':>6s} {'=gen?':>5s} {'acc%':>6s} "
          f"{'tops':>5s} {'chg':>6s}")
    verdicts = collections.Counter()
    hits = []
    for cfg0 in man:
        cfg = normalize(cfg0)
        tag = cfg["tag"]
        gen_s = splits(cfg["generating_newick"], ntax)
        for op in cfg["operators"]:
            answers = {}
            rows = []
            for st in cfg["starts"]:
                run = f"{tag}_{st}" if op == "all" else f"{tag}_{op}_{st}"
                tp = os.path.join(d, run + ".trprobs")
                if not os.path.exists(tp):
                    continue
                res = top_tree(tp, ntax)
                if res is None:
                    continue
                s, pp = res
                a = acc_rate(os.path.join(d, run + ".log"), MOVE[op])
                nn, ntop, chg = tfile_stats(os.path.join(d, run + ".t"), ntax)
                answers[st] = (s, pp)
                rows.append((st, pp, s == gen_s, a, ntop, chg))
            if not rows:
                continue
            for st, pp, isgen, a, ntop, chg in rows:
                print(f"{tag:6s} {cfg['shape']:5s} {cfg['t_int']:5} "
                      f"{cfg['t_long']:5} {cfg['pattern']:5s} {op:4s} {st:5s} "
                      f"{pp:6.3f} {str(isgen):>5s} "
                      f"{('n/a' if a is None else f'{a:.2f}'):>6s} {ntop:5d} {chg:6d}")
            # verdict for this config/operator
            distinct = {s for s, _ in answers.values()}
            confident = [pp for _, pp in answers.values()]
            if len(distinct) > 1 and min(confident) > 0.9:
                verdicts["TRAP: starts disagree, all confident"] += 1
                hits.append((tag, op, cfg))
            elif len(distinct) > 1:
                verdicts["starts disagree but not confident"] += 1
            elif all(s == gen_s for s, _ in answers.values()):
                verdicts["all starts -> generating tree (healthy)"] += 1
            elif min(confident) > 0.9:
                verdicts["all starts agree, confidently, on a NON-generating tree"] += 1
                hits.append((tag, op, cfg))
            else:
                # Diffuse posterior: the MAP is not the generating tree, but nothing is
                # being asserted.  Healthy mixing with an unidentifiable truth, not a trap.
                verdicts["diffuse posterior, MAP not the generating tree"] += 1
    print()
    for k, v in verdicts.most_common():
        print(f"{v:4d}  {k}")
    if hits:
        print("\nCandidates:")
        for tag, op, cfg in hits:
            print(f"  {tag} {op}  shape={cfg['shape']} t_int={cfg['t_int']} "
                  f"t_long={cfg['t_long']} pattern={cfg['pattern']}")
    else:
        print("\nNo candidate found in this sweep.")

if __name__ == "__main__":
    main()
