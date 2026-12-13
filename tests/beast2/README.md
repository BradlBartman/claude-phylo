# BEAST 2 runs

`b2_*.xml` are the inputs; the alignments are the same simulated 4-taxon JC69
data as `tests/mrbayes/`. SubtreeSlide is the **only** topology operator — no
Exchange, no WilsonBalding — so every topology change must cross the wall.
`optimise="false"` pins the window at 0.01.

Reproduce (BEAST 2 is pure Java and needs no BEAGLE):

    java -cp BEAST/lib/launcher.jar beast.pkgmgmt.launcher.BeastLauncher \
         -overwrite -seed 12345 b2_caseC_unif.xml
    python ../../scripts/analyze_beast2.py b2_caseC_unif.trees \
         --window 0.01 --log-every 2000

`operator_tables.txt` holds BEAST's own operator tables. Note that
SubtreeSlide's `Pr(acc|m)` there is 0.74-0.87 and is **not** the escape rate:
most accepted slides only move a node height.
