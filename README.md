# ShaliziPhylo

A Lean 4 + Mathlib formalization of posterior topological consistency and effective
information in Bayesian phylogenetics. The sites may be dependent and the substitution model
may be misspecified. The approach follows Shalizi (2009), *Dynamics of Bayesian updating with
dependent data and misspecified models*.

No `sorry`. The headline results depend only on `propext`, `Classical.choice` and `Quot.sound`
(see the `#print axioms` lines in `ShaliziPhylo.lean`).

## Build

Standard route (downloads a prebuilt Mathlib):

    lake exe cache get
    lake build

`lean-toolchain` and `lakefile.toml` pin the toolchain and Mathlib revision, so the build is
reproducible. `build.sh` is an offline alternative that reuses an existing Mathlib build in a
sibling directory; it is specific to the author's machine and is not needed.

## Status

This is exploratory work, not a paper. The Lean statements are machine-checked and `sorry`-free,
but what they mean for practice is argued informally in the prose below and has not been validated
on simulated or real data. Attributions to the literature are from memory and should be checked
before being relied on. See *Modelling choices* at the end for what the formal statements do and
do not assume.

## Map of results

| File | Result | Corresponds to |
|---|---|---|
| `Integrated.lean` | `tendsto_log_evidence`: `(1/t) log ∫e^{f_t}dμ → -h*` | Shalizi Lemma 3 and the matching upper bound |
| | `post_tendsto_zero`: `Π_t(A) → 0` when `ess inf_A h > h*` | Shalizi Thm 3 |
| | `tendsto_log_post`: `(1/t) log Π_t(A) → -(h(A) - h*)` | Shalizi Thm 4 |
| | `post_concentrates` | posterior concentration |
| `Patterns.lean` | `loglik_eq_mul_sum_empFreq` | pattern sufficiency |
| | `uniformAEP_of_empFreq` | Shalizi Assumptions 3 and 5 hold for any site process whose pattern frequencies converge |
| `Consistency.lean` | `empFreq_tendsto_ae` | strong law under lag-`D` dependence (Etemadi SLLN on `D+1` residue classes) |
| | **`topological_consistency`** | **Theorem 1**: a.s. consistency under `D`-dependence and misspecification |
| | `topological_rate` | Theorem 1, exact exponential rate |
| | `topological_consistency_robust` | Theorem 1, misspecification radius `‖p*-p₀‖₁ < κ/(2L)` |
| `Dependence.lean` | `LagIndep`, `BlockIndep`, `BlockIndep.lagIndep` | the two independence hypotheses |
| | `gMean`, `gVar`, `empFreq`, `trueLaw`, `integral_centered_mul_le` | the site process and its second moments |

### Beyond finite-range dependence: correlation decay (`Mixing.lean`)

`CorrDecay Pr Y c` says that for every function `g`, the covariance of `g` at two sites `k` apart is
at most `c k · Var g` (a ρ-mixing-type condition). The factor `2D+1` is replaced by the long-run
inflation `inflation c n = c 0 + 2 ∑_{1≤k<n} c k ≤ T`.

| Result | Statement |
|---|---|
| `LagIndep.corrDecay`, `inflation_lagProfile_le` | lag-`D` independence is a special case, with `T = 2D+1` |
| `integral_sq_sum_centered_le_of_corrDecay` | `E[(∑ (g(Yᵢ)-Eg))²] ≤ n · inflation · Var g` |
| `ae_tendsto_avg_of_var_le` | strong law from a linear variance bound, without independence (geometric subsequences, Borel–Cantelli) |
| `empFreq_tendsto_ae_of_corrDecay` | a.s. convergence of pattern frequencies |
| **`topological_consistency_of_corrDecay`**, `topological_rate_of_corrDecay` | **Theorem 1** under correlation decay |
| **`integral_sum_sq_empFreq_le_of_corrDecay`** | **Theorem 2**: `E‖p̂ₙ-p*‖₂² ≤ T(1-1/K)/n` |
| `topology_error_bound_of_corrDecay` | `P(topology error) ≤ 4T(K-1)L²/(nΔ²)` |
| `integral_sq_sum_centered_le`, **`integral_sum_sq_empFreq_le`**, **`topology_error_bound`** | the lag-`D` corollaries, `T = 2D+1` |
| `topology_error_bound_nucleotide` / `_aminoAcid` / `_threeDi` | blocks of `m` characters: `K = 4^N`, `20^N`, `20^N`; factor `2m-1` |
| `geomProfile`, `inflation_geomProfile_le` | geometric decay, as a hidden Markov chain gives: `T ≤ 1 + 2/(1-ρ)` |
| `integral_sum_sq_empFreq_le_loci` | `L` loci of `m` sites: error `≤ 2(1-1/K)/L`, in which `m` cancels |

### Integrating over the alignment and the model (`Integration.lean`)

`w τ a` is the joint weight `π(τ,a)·p(S | τ,a)`, with `a` ranging over (alignment, model) pairs.
Compare `integratedPost w τ ∝ ∑ a, w τ a` with `plugPost w a₀ τ ∝ w τ a₀`, and write
`condNuis w a₀ τ = p(Â,M̂ | S,τ)`.

| Result | Statement |
|---|---|
| `plugPost_eq_tilt` | the plug-in posterior *is* the integrated posterior tilted by `condNuis` |
| **`logOdds_shift`** | **exact**: plug-in log-odds = integrated log-odds + log-ratio of `condNuis`. The two agree on `τ` vs `τ'` iff the chosen alignment and model are equally plausible under both |
| `tvDist_tilt_le` | tilting by a weight spanning `[a,b]` moves a distribution by at most `(√b−√a)/(√b+√a)` in TV (sharp) |
| `tvDist_tilt_le_tanh` | the same bound as `tanh (Ω/4)` when the span is a factor `exp Ω` |
| **`abs_cladeProb_sub_le`** | **every** clade probability moves by at most `tanh (Ω/4)`, uniformly over clades |
| `mixVar_eq` | law of total variance for the branch-length mixture: `Var_int = E[within] + Var[between]` |
| `within_le_mixVar` | the plug-in reports only the within term, understating uncertainty by exactly `Var[between]` |
| `abs_mixMean_sub_le` | the branch-length mean shift is at most `(1 − v a₀)·D`; it does not shrink with more sites |

The contrast is the point: the topology has a *safety margin* (it only moves once `Ω` is large
enough to overcome the margin), while branch lengths shift continuously and their reported
uncertainty is understated by a factor that does not vanish as sites accumulate.

### MCMC on tree space (`MCMC.lean`)

A finite kernel `P` with stationary distribution `π` in *landscape* form
`π x = exp(−n·a x)/Z`, where `a x` is the per-site profile deficit (so `a = 0` at the optimum,
`a τ = Δ τ` elsewhere). An elementary bottleneck argument, with no spectral theory: `stay` is
written as a recursion on the killed kernel, so no path measure is needed.

| Result | Statement |
|---|---|
| `flowIn_eq_flowOut` | equilibrium flow balance across a cut (needs stationarity only, not reversibility) |
| **`survival_ge`** | `π S − t·flow ≤ ∑_{x∈S} π x · stay t x` — escaping `S` takes `≳ π S / flow` steps |
| `survival_prob_ge` | the same as a survival probability from `π` conditioned on `S` |
| **`flowOut_le_bdry`** | for any kernel supported on the proposal graph, `flow ≤ π(∂S)` — the bound never mentions `P` |
| `bdry_ratio_le` | `π(∂S)/π(S) ≤ |∂S|·exp(−n(B−Δ))`, `B` the pass height, `Δ` the basin depth |
| **`trapping_local`** | survival `≥ 1 − t·|∂S|·exp(−n(B−Δ))`, so escape needs `t ≳ exp(n(B−Δ))/|∂S|` |
| `trapping_tempered` | tempering `a ↦ β·a` multiplies the exponent by `β` |
| `flowOut_indep` | an ideal global sampler has `flow = π S · π Sᶜ`: no `exp(n·)` factor at all |

**Bounding the strategies.** `trapping_local`'s hypotheses say nothing about the acceptance rule,
so the bound holds simultaneously for *every* Metropolis–Hastings chain on a given proposal graph:

| Strategy | What it changes | Effect on the bound |
|---|---|---|
| Any local MH (NNI/SPR) | — | `t ≳ exp(n(B−Δ))/\|∂S\|` |
| Retuning proposals or acceptance | nothing in the bound | provably no help |
| Tempering by `β` | `π` | exponent `× β`; with `β = 1/T` it is the same correction that repairs calibration |
| Richer proposals (TBR, mode-jumping) | the graph | certificate collapses once a high-mass state gains a cross-edge |
| Ideal global/independence sampler | the graph (complete) | `t ≳ 1/π(Sᶜ)`, no `n` dependence |

**Escape guarantees (upper bounds).** The matching positive direction:

| Result | Statement |
|---|---|
| `escapeRate_of_out_ge` | a uniform lower bound on outward one-step mass gives an escape rate |
| **`stay_le_pow`** | a uniform escape rate `δ` makes survival decay as `(1−δ)^t` — escape in `O(1/δ)` steps |
| `survival_prob_le`, `pow_le_exp_neg` | the same from `π` conditioned on `S`, and `(1−δ)^t ≤ exp(−tδ)` |
| **`escapeRate_covering`** | if the kernel dominates by a factor `r` a Metropolis independence sampler whose proposal covers the target (`c·π ≤ q ≤ C·π`), the escape rate is `≥ r·(c²/C)·π(Sᶜ)` |
| **`modeJump_escape`** | hence survival `≤ (1 − r·(c²/C)·π(Sᶜ))^t` — geometric escape with **no** `exp(n·)` factor |

So the difficulty moves from the landscape to the covering ratio `C/c²`, which is the price of an
imperfect global proposal and, for a variational/SBN proposal, a direct measure of how well the
approximation covers the posterior. The theorem converts "does mode jumping work?" into "how well
does `q` cover `π`?" — the right reduction, but not a free lunch.

The reading: the exponential obstruction comes from *locality of the proposals*, not from the
shape of the posterior, and concentration is what builds the barrier — so the regime where
inference is statistically sharpest is the one where a local chain mixes worst.

### Escape times on the real state space (`TreeSpace.lean`)

`MCMC.lean` above is a finite idealization: `V` is a topology set with everything else integrated
out, `π` is assumed to have the landscape form `π x = exp(-n * a x)/Z`, and the boundary of a cut
is combinatorial. `TreeSpace.lean` drops all three. The state space is

    TreeState T F = Σ τ : T, F τ

a topology `τ` together with the node heights and continuous parameters `F τ` that live on it --
for BEAST, ranked rooted topologies with node heights, clock rates, substitution and demographic
parameters; for MrBayes, unrooted topologies with branch lengths and model parameters. Nothing is
integrated out. Cuts are `topoCut A = topo ⁻¹' A`, "the topology lies in `A`". The chain is a
`Kernel X X` with `Kernel.Invariant`: stationarity only, no reversibility, no landscape form, and
**no asymptotic parameter `n`** -- the bounds are ratios of posterior masses, which is what a run
can estimate.

| Result | Statement |
|---|---|
| `flowIn_eq_flowOut` | flow balance across a measurable cut, from stationarity alone |
| `killIter`, `surv` | the killed chain as an iterated `Kernel` composition, so measurability is free |
| **`survMass_ge`** | `π S ≤ survMass t + t * flowOut` — escape needs `t ≳ π S / flowOut` |
| `le_mul_flowOut_of_survMass_eq_zero` | the contrapositive: certain escape by `t` forces `π S ≤ t * flowOut` |
| **`flowOut_le_eps`** | `flowOut ≤ ε * π S + π {x ∈ S : P x Sᶜ > ε}` — **no locality assumption at all**, so it covers a proposal that can change topology from anywhere with small probability; the finite theory's combinatorial boundary is the case `ε = 0` |
| `WallConfined`, `flowOut_le_wall` | a height-crossing proposal can only leave from the tube around the wall `{hᵢ = hⱼ}` (a zero-length internal branch), and then `flowOut ≤ π(S ∩ W)`, a bound that never mentions `P` |
| `WallRegular` | the tube's mass grows at most linearly, `π(tube w) ≤ C * w`. Mathlib has no co-area formula, so this is a *named hypothesis* whose constant `C` is the posterior density of the critical internal branch at zero — readable off a completed run |
| **`flowOut_le_wall_mul`** | **the tuning ceiling**: escape rate `≤ C * w`. Widening the proposal window buys escape *linearly*, never exponentially |
| `escape_time_ge_of_wall` | hence `π S ≤ t * (C * w)`: halving the window doubles the time |
| **`not_exists_uniform_escape`** | for a height-crossing proposal the one-step escape probability is *exactly zero* at states far from the wall, so no uniform `δ > 0` exists. A no-go, not a proof weakness |
| `surv_le_pow` | the positive direction: a uniform one-step survival bound `r` gives `surv t ≤ r ^ t` — available for a jump proposal, provably unavailable for a slide |
| `killIter_add`, `killIter_compl_eq_zero` | semigroup law and support of the killed chain |
| **`surv_le_pow_block`** | geometric escape over **blocks** of `k` steps. This is the two-sided result: a per-step uniform bound fails for a slide, but over `k` steps -- long enough for the heights and parameters to re-equilibrate within the topology -- escape is uniformly bounded, and survival after `m` blocks is `≤ r ^ m`. The hypothesis is measurable: `k` is the within-topology autocorrelation time, which every BEAST and MrBayes log reports as an ESS |
| `lintegral_finsetSum`, `flowOut_le_sum`, `flowOut_le_two` | flow decomposes along the operator list -- the sum over the table a BEAST XML or MrBayes `mcmcp` block configures |
| **`escape_time_ge_of_mixture`** | **the assembled bound**: for a slide operator of weight `ws` confined to the width-`w` tube plus a jump operator of weight `wj` with escape mass `≤ A`, certain escape by `t` forces `π S ≤ t * (ws * (C * w) + wj * (A * π S))` |
| `measurable_topo`, `measurableSet_topoCut` | the concrete sigma-type space supports all of the above |

**What this says to a BEAST or MrBayes user.** Expected iterations to leave the current topology
are at least `1 / (ws * C * w + wj * A)`, where `C` is the posterior density of the contested
internal branch at zero. So **topological mixing is governed by the posterior density of short
internal branches** -- if that node's posterior excludes zero length, the chain is topologically
frozen, and the bound says by how much. People already plot those posteriors; this says they are
the mixing diagnostic.

Two consequences for the two programs:

* BEAST X's HMC applies to the continuous coordinates, and topology is discrete, so the topology
  proposal graph is unchanged and `escape_time_ge_of_mixture` is untouched by it. What HMC *does*
  do is make `surv_le_pow_block`'s hypothesis hold, which makes the lower bound **tight** rather
  than merely one-sided.
* MrBayes's Metropolis coupling has `Heat = 1 / (1 + T * (ID - 1))` (`src/mcmc.c`). That heat is
  the `β` of `MCMC.trapping_tempered`: four chains at `T = 0.1` reduce the barrier exponent by
  23%. Tempering shaves a constant fraction off an exponent; it does not remove it.

**What these bounds cannot do.** They are *lower* bounds on escape time -- hardness certificates.
They say when a chain is stuck, not that one has converged. `π S` is not estimable from a trapped
run, which is why the rate form is the usable one. `WallRegular` is a hypothesis, not a theorem.
And they are silent on continuous-parameter mixing, which is exactly what HMC improved.

## Using the bound on a real run: `scripts/escape_time.py`

Instantiates `escape_time_ge_of_mixture` from what a finished BEAST or MrBayes
run already reports. Stdlib Python only.

    python scripts/escape_time.py --branch-lengths run.log --column branch.contested \
        --window 0.005 --slide-weight 15 --jump-weight 21 --other-weight 36 \
        --jump-accept 1e-9 --generations 100000000 --ess 400 --chains 4 --temp 0.1

Inputs, all of them things you have: posterior samples of the contested internal
branch length (BEAST `.log`, MrBayes `.p`, or plain text), the slide operator's
window `w`, the configured operator weights, an acceptance-rate bound for the
jump operator, and optionally the within-topology ESS and the MC³ settings.

It reports the escape rate `ws * pi(tube w) + wj * A`, hence a lower bound of
`1 / rate` iterations before the chain can leave its current topology. Note that
`pi(S)` cancels, so you never need the basin's posterior mass — which matters,
because a trapped run cannot estimate it.

Two figures are given and the difference is the point:

* **Certified** — the empirical `pi(branch < w)`, distribution-free. When no
  sample falls below `w` the rule of three caps it at `3/n`, so **from `n`
  posterior samples you cannot certify an escape time beyond about `n/3`
  iterations** however frozen the chain really is. That is the same
  "`pi(S)` is unknowable from a trapped run" problem in another guise.
* **Extrapolated** — a gamma fit to the branch posterior, extrapolated to `w`.
  Model-based, not a bound, but it goes far past the `3/n` floor. Where mass does
  exist near zero the two agree to three digits, which is a useful check on the
  fit.

It also prints the tuning ceiling (doubling `w` at most halves the time — linear,
never exponential), the MC³ effect using MrBayes's own `Heat = 1/(1 + T*(ID-1))`,
and whether `surv_le_pow_block`'s hypothesis holds, i.e. whether the figure is a
two-sided estimate or only a floor.

Worked example, a well-supported node (10,000 samples, mean branch 0.05, `w` =
0.005): no sample below `w`, so the certified bound saturates at 10,667
iterations, while the fitted tail gives `pi(tube) = 5.6e-9` and a bound of
5.5e8 iterations — about 76 hours at 2,000 it/s — with the slide term carrying
97% of it and the bound reported as tight because the within-topology
autocorrelation time is far shorter. A weakly supported node from the same
script escapes in 8 iterations, and the run says so.

## Validation: `scripts/validate_escape_time.py`

The bound is tested against a sampler whose escape rate can be measured. The
script builds a Metropolis chain on 4-taxon unrooted tree space with a real
Jukes-Cantor likelihood (Felsenstein pruning over site patterns), an Exp(10)
branch prior, and the two operator classes the theorem distinguishes:

* `slide` -- propose `v' = v + U(-w, w)` on the internal branch; if `v' < 0`,
  reflect to `-v'` and switch topology. Symmetric, so the Hastings ratio is 1.
  A topology change needs `v < w`, which is exactly `WallConfined` with
  tube `{internal branch < w}`. This is how a height-crossing proposal changes
  topology in BEAST (subtree-slide) and MrBayes (the extending/LOCAL family).
* `jump` -- propose another topology keeping branch lengths; no wall crossing,
  acceptance is a likelihood ratio. An SPR / Wilson-Balding analogue.
* `pendant` -- sliding windows that cannot change topology, so they only dilute.

The theorem bounds `flowOut(S) / pi(S)` for **one** basin, so the measurement
tracks escapes out of the dominant topology divided by time spent in it. (The
raw count of all topology changes is about 3x larger, because after escaping
the chain sits in a low-posterior topology and bounces straight back.)

| case | true branch / sites | pi(tube w) | bound rate | measured per-basin rate | measured / bound |
|---|---|---|---|---|---|
| A weak | 0.004 / 150 | 0.626 | 0.1090 | 0.00675 ± 0.00012 | **0.062** |
| B moderate | 0.015 / 300 | 0.770 | 0.1320 | 0.00476 ± 0.00010 | **0.036** |
| C strong | 0.12 / 2000 | 0 of 32,000 | 0 | 0 escapes in 500,000 it | consistent |

**The bound holds in every case** (the theorem requires measured / bound <= 1),
and case C is the one that matters: the bound says frozen and the chain does not
move once in half a million iterations.

Two independent estimates of the true rate agree, which validates the harness
rather than the theorem: an exact per-state calculation averaged over the basin
gives 0.00637 for case A against the free chain's 0.00675 ± 0.00012, and 0.00502
against 0.00476 ± 0.00010 for case B.

**How loose is it?** 16x in case A, 28x in case B. About 4x of that is the
geometric factor `(w - v) / 2w` -- being inside the tube is not the same as
proposing across it. The rest is the **acceptance probability on crossing**,
which `flowOut_le_wall` deliberately ignores so that it holds for every
acceptance rule. That generality is what makes the bound robust and also what
makes it conservative; a sharper theorem would weight the tube mass by
acceptance, and the measured `E[slide escape per attempt]` here shows how much
there is to gain.

End to end, `escape_time.py` on case C's branch samples returns a certified
bound of 51,200 iterations -- capped by `3/n`, and the chain really did exceed
500,000 -- while the gamma extrapolation correctly reports the slide route as
negligible and the jump term as the only one that matters.

### Tested against MrBayes 3.2.7

MrBayes 3.2.7a was run on the same simulated alignments (`tests/mrbayes/`),
20,000,000 generations, one chain, MC3 off, JC69, Exp(10) branch prior --
matching the sampler above. Its reported per-move acceptance rates give the
measured escape rate directly, with no instrumentation.

MrBayes's own default topology weights, from its startup report: ExtSPR
11.11%, NNI 11.11%, ParsSPR 11.11%, so **33.33% of all proposals are topology
moves**; the rest are Multiplier 44.44%, Nodeslider 15.56%, TLMultiplier 6.67%.

| | ExtSPR | NNI | ParsSPR | measured rate | bound | measured / bound |
|---|---|---|---|---|---|---|
| caseA, 2 informative sites | 8.2% | 8.3% | 7.0% | 0.02611 | 0.02766 | **0.944** |
| caseC, 194 informative sites | 0.0% | 0.0% | 0.0% | 0 observed | < 1.5e-7 | consistent |

**On real MrBayes the bound is tight to 6%**, against 16-28x conservative for
the wall-crossing sampler above. The reason is structural: all three of
MrBayes's default topology moves are **jumps**, not height-crossing slides.
The loose term -- the tube mass, which ignores acceptance -- does not apply to
MrBayes at all, and the jump term `wj * A` is nearly exact. Anyone reading
these bounds for MrBayes should use the jump term and ignore the slide term.

In caseC, **0 of 6,666,000 topology proposals were accepted in 20 million
generations.** By the rule of three that certifies `A < 4.5e-7`, hence an
escape time of at least 6.7 million generations -- computed from the run's own
output, with no simulation. The chain ran three times that and never moved.

The diagnostic trap is visible in the same output: while no topology move was
ever accepted, the branch-length moves were accepted at 25.8%, 8.1% and 25.6%.
Continuous-parameter diagnostics look healthy. And the reported topology
posterior is `1.000000` over all 75,001 samples -- certainty, from a chain that
never once tested an alternative. For contrast caseA, which does mix, reports
0.9426 and visits the alternatives.

### Tested against BEAST 2.7.7 -- the slide term

BEAST X needs native BEAGLE, which would not install here. **BEAST 2 is pure
Java and needs none**, so the slide term was tested there instead
(`tests/beast2/`). SubtreeSlide was made the **only** topology operator -- no
Exchange, no WilsonBalding -- so every topology change has to cross the wall,
which isolates exactly the term MrBayes could not exercise.
`optimise="false"` pins the window at `w = 0.01`.

| case | kernel | pi(tube w) | bound | measured | measured / bound |
|---|---|---|---|---|---|
| caseA weak, logged every generation | uniform | 0.2333 | 15 gens | 1,389 gens | **0.0105** |
| caseA weak, logged every 10 | uniform | 0.2338 | 15 gens | 1,610 gens | 0.0090 |
| caseC strong, 20M gens | uniform | 0 of 10,001 | >= 11,334 gens | 0 changes | consistent |
| caseC strong, 20M gens | **gaussian** (BEAST default) | 0 of 10,001 | >= 11,334 gens | 0 changes | consistent |
| caseC strong, 200k samples | uniform | 0 of 200,001 | >= 226,666 gens | 0 changes | consistent |

**The bound holds on real BEAST, and it is 95x conservative.** Logging every
single generation gives 0.00072 escapes per generation against 0.000621 when
logging every tenth, so the sampling interval hides nothing -- which is the
check worth doing, since a violation would hide precisely in rapid flips.

Put beside MrBayes this settles which half of the bound is weak:

| | operator class | measured / bound | conservatism |
|---|---|---|---|
| MrBayes 3.2.7 | jumps (ExtSPR, NNI, ParsSPR) | 0.944 | **1.06x -- tight** |
| BEAST 2.7.7 | wall-crossing slide | 0.0105 | **95x -- loose** |
| own sampler | wall-crossing slide | 0.036-0.062 | 16-28x |

The slide term is loose because being inside the tube is necessary but far from
sufficient: the slide must also carry the node past its parent *and* be
accepted, and `pi(tube w)` ignores both. The jump term is tight because `wj * A`
is nearly the whole story. **Use the jump term; treat the slide term as an
order-of-magnitude floor.**

In caseC the internal edge never came within nine window-widths of zero
(minimum 0.0876 against `w` = 0.01) and the topology never changed in 20 million
generations, under the Gaussian default as well as the uniform kernel. So the
`gaussian="true"` gap noted below is real in theory and made no difference here.

A trap for anyone instantiating these bounds from a BEAST run: the operator
table reports `Pr(acc|m)` of 0.74-0.87 for SubtreeSlide, and that is **not** the
escape rate -- most accepted slides only move a node height. Using it as `A`
would overstate escape by three orders of magnitude. The rate has to be counted
from the sampled trees, which is what `scripts/analyze_beast2.py` does.

### The rest of the theory, checked against MrBayes

Everything above tests `MCMC.lean` / `TreeSpace.lean`. The other modules were
checked too (`tests/theory/`), all against MrBayes 3.2.7 on 4-taxon simulated
data.

**Pattern sufficiency (`Patterns.lean`) -- confirmed exactly.** The same
alignment in original, randomly permuted and reversed site order, scored on a
fixed user tree:

| | unique patterns | initial lnL |
|---|---|---|
| original | 94 | -5544.275058 |
| permuted | 94 | -5544.275058 |
| reversed | 94 | -5544.275058 |

Identical to every digit MrBayes prints. MrBayes in fact compresses to patterns
internally and reports the count, so the module describes what the program
actually does.

**Consistency (`Consistency.lean`) -- confirmed.** JC data, JC analysis,
posterior probability of the true split:

| n sites | 100 | 300 | 1,000 | 3,000 | 10,000 |
|---|---|---|---|---|---|
| PP(true split) | 0.330 | 0.996 | 1.000000 | 1.000000 | 1.000000 |

At n = 100 all three topologies sit near 1/3, as they should.

**Convergence is to the KL projection, not the truth -- confirmed, and this is
the one that matters.** Data simulated with among-site rate variation (70%
invariable sites) and long branches on the two *non-sister* taxa T1 and T3,
then analysed under JC with equal rates -- a misspecified model:

| n sites | 100 | 300 | 1,000 | 3,000 | 10,000 |
|---|---|---|---|---|---|
| PP of the **true** split | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 |
| PP of **(T1,T3)\|(T2,T4)** | 0.994 | 0.9996 | **1.000000** | **1.000000** | **1.000000** |

The posterior converges, monotonically and with rising confidence, on the wrong
tree. More data makes MrBayes more certain of the wrong answer. That is exactly
what the theorem says -- concentration on `tau-dagger`, the KL projection, which
equals the true tree only when the model is right -- and it is why the
inconsistency of parsimony is an instance of the theorem rather than a
counterexample to it.

**Integration bound (`Integration.lean`) -- holds, non-vacuously.** A real
MrBayes JC posterior reweighted to JC+Gamma; `Omega` is the realised log-weight
range and the claim is that every clade probability moves by at most
`tanh(Omega/4)`:

| alpha | Omega | tanh(Omega/4) | largest move | used | reweighting ESS |
|---|---|---|---|---|---|
| 5.0 | 1.439 | 0.345 | 0.0239 | 6.9% | 97.5% |
| 2.0 | 1.786 | 0.419 | 0.0297 | 7.1% | 96.0% |
| 1.0 | 3.579 | 0.714 | 0.0685 | 9.6% | 79.8% |
| 0.5 | 6.231 | 0.915 | 0.1537 | 16.8% | 28.0% |

Holds every time, at 7-17% of the allowance. Two honest caveats, both now
printed by the script. `tanh(Omega/4) -> 1` as `Omega` grows, so a "pass" at
large `Omega` is vacuous -- the informative rows are the top ones, where the
bound is well below 1 and still not violated. And importance reweighting
degrades as `Omega` grows: by `alpha` = 0.5 the ESS is down to 28%.

This is **model** uncertainty on a **fixed** alignment. Integrating over
alignments is a different and far more expensive problem (BAli-Phy territory)
and is *not* tested here.

As a by-product the scorer used for this was checked against MrBayes itself:
over 100,001 sampled trees the JC log-likelihoods agree to better than 1e-3 on
100% of them, the residual being MrBayes 3.2.7's single-precision likelihood
calculator.

**Dependence and calibration (`Mixing.lean`) -- partly
confirmed, and my earlier framing was wrong.** Two conditions with *identical*
information: 50 independent site columns, versus those same 50 columns each
repeated 20 times (n = 1,000 sites, effective sample size still 50), analysed
under the usual independent-sites model. 100 replicates each:

| | coverage of 95% set | truth given <= 5% | asserts PP ~ 1.000 |
|---|---|---|---|
| iid, n = 50 | 99.0% [94.6, 99.8] | 1.0% [0.2, 5.4] | 34 of 100 |
| blocked, n_eff = 50 | 96.0% [90.1, 98.4] | 4.0% [1.6, 9.9] | **61 of 99** |

The overconfidence is real and significant: on identical information the blocked
analysis claims near-certainty almost twice as often (61.6% vs 34.0%, two-
proportion p = 9.6e-5), and when it asserts PP = 1.000 it is wrong 6.6% of the
time. A calibration table binned by asserted confidence shows the gap.

But **credible-set coverage does not collapse** -- 96.0% against a nominal 95%,
with a confidence interval overlapping the iid case. Earlier in this work I
quoted "~7% coverage of a nominal 95% interval"; that figure was about
continuous parameters across many loci and **does not transfer to a topology
credible set**. With only three topologies the 95% set usually contains two of
them, so coverage is structurally hard to break. The dependence failure shows up
as inflated certainty, not as lost coverage. Anyone repeating this on larger
taxon sets, where the topology space is big enough for coverage to be a sharp
instrument, may well see something different.

### What has not been tested

BEAST X specifically. v10.6.0 installs and runs but needs native BEAGLE: its
`--java` fallback hits an unimplemented `getSiteLogLikelihoods` in
`GeneralBeagleImpl`, and the BEAGLE 4.0.0 MSI fails with error 1603. BEAST 2.7.7
stands in for it above, which covers the same subtreeSlide geometry but not
BEAST X's own HMC operators.

One thing the BEAST distribution did settle: BEAUti's default operator weights,
read from `examples/Benchmarks/benchmark1.xml`, are subtreeSlide 15,
narrowExchange 15, wideExchange 3, wilsonBalding 3, uniform 30. An earlier
version of the example above used `--jump-weight 3`, counting only
wilsonBalding; narrowExchange and wideExchange are jumps too, so the jump
weight is 21, not 3. The jump route in BEAST matters far more than that example
implied, and the example is corrected.

Also worth flagging for anyone applying `WallConfined` to BEAST: subtreeSlide's
default is `gaussian="true"`, whose kernel has unbounded support. There is then
no hard window `w` and the tube is all of space, so the theorem as stated
applies literally only to `gaussian="false"`. A Gaussian version would need the
tube mass replaced by a tail integral.

## Modelling choices

- Shalizi's sieve `G_t` is taken to be the whole parameter space. This works because the
  finite-pattern likelihood converges *uniformly* in the parameter, so his Assumptions 5–7 hold
  automatically.
- Dependence is pairwise lag-`D` independence with a common marginal. Blocks of `m` characters
  that are independent across blocks give `D = m - 1` (`BlockIndep.lagIndep`).
- The prior `μ` is any finite measure on any measurable parameter space. Branch-length
  compactness enters only through the bound `|log P θ x| ≤ L`.
- Essential infima are handled via the predicate `IsEssInf`. `exists_isEssInf` shows they exist
  for bounded functions.
- `MCMC.lean`'s state space is finite and its `π` has the landscape form
  `π x = exp(-n * a x)/Z`; it is a finite idealization of what a sampler runs.
  `TreeSpace.lean` is the version without those assumptions, on the real state space, and is
  what to cite when the claim is about BEAST or MrBayes specifically.
- Theorem 2 is a Chebyshev-type bound, so it scales as `1/n` rather than exponentially, and
  `K = |Σ|^N` makes it loose when there are many taxa. The *ratio* `2D+1` between the
  dependent and independent cases is the effective-information statement.

## Fixes prompted by the BAli-Phy papers

Three papers on joint alignment-and-phylogeny estimation — Redelings & Suchard
(2005), and the BAli-Phy software papers — identify three real defects in the
bounds here. All three fixes are formalized and `sorry`-free.

### 1. Integration: `tanh(Ω/4)` is vacuous on real data

`tvDist_tilt_le_tanh` bounds the movement of a clade probability under
integration over alignment and model by `tanh(Ω/4)`, where `exp Ω` is the range
of the tilt weight. That is the **worst case over all baseline probabilities**,
attained only at `p = 1/(1 + exp(Ω/2))`.

Redelings & Suchard (2005), Table 2 gives the numbers. Going from a fixed
ClustalW alignment to joint estimation moves a partition from `PP = 0.553` to
`0.998`, and the MAP topology from `0.308` to `0.996` — log-odds shifts of 6.00
and 6.33 nat. Since `logOdds_shift` gives `|shift| ≤ Ω`, the data force
`Ω ≥ 6.327`. At that `Ω`, `tanh(Ω/4) = 0.919`:

| baseline PP | odds bound permits | `tanh(Ω/4)` permits |
|---|---|---|
| 0.010 | 0.850 | 0.929 |
| 0.100 | 0.984 | **1.000** |
| 0.308 | 0.996 | **1.000** |
| 0.553 | 0.999 | **1.000** |

The `tanh` bound permits *certainty* for any clade starting above `PP = 0.081`.
It forbids nothing in the regime anyone cares about.

**Fix:** `tilt_odds_le` and `tilt_le_of_odds` in `Integration.lean`. The tilt
multiplies the **odds** of every event by at most `exp Ω`, so

`P_w(A) ≤ p e^Ω / (p e^Ω + 1 − p)`, `p = P(A)`.

This is sharp, it implies the `tanh` bound (which is its maximum over `p`), and
it never permits certainty from a baseline below 1. Both rows of Table 2 sit
just inside it (0.998 against a cap of 0.9986; 0.996 against 0.9960).

`scripts/odds_bound.py` reproduces the table above.

*A test that does not work:* calibrating `Ω` on one clade and predicting another.
A single observed shift gives only a **lower** bound on `Ω`, since `Ω` is the
global range of the weight. Calibrating on the partition row gives `Ω = 6.00` and
then "fails" on the MAP row — a defect of the test, not of the theorem.

### 2. Mixing: an indel process is not lag-`D`

The affine-gap pairwise HMMs that put a prior on alignments couple **every** pair
of columns: the correlation decays geometrically in separation but never reaches
zero. So `LagIndep Pr Y D` holds for no `D`, and none of its corollaries
applies to a joint alignment-and-tree model.

**Fix:** `geomProfile`, `geom_range_le`, `inflation_geomProfile_le` and
`one_le_inflation_geom` in `Mixing.lean`. `CorrDecay` with profile `ρ^k` gives
variance inflation `T ≤ 1 + 2/(1 − ρ)`, hence effective sample size
`n(1 − ρ)/(3 − ρ)`. (The sharp constant is `(1 + ρ)/(1 − ρ)`; the extra 2 is
immaterial as `ρ → 1`, where both behave like `2/(1 − ρ)`.) `CorrDecay` was
already the hypothesis of `topology_error_bound_of_corrDecay`, so the existing
consistency and rate theorems now cover geometrically mixing sites.

### 3. Dependence: what it does and does not cover

`LagIndep` is satisfied by **concatenated loci** — each locus a block, `D = m−1`
— which is the dependence that matters for multi-locus data under incomplete
lineage sorting. Made explicit:

**`integral_sum_sq_empFreq_le_loci`**: `L` loci of `m` sites each give `n = L·m`
sites but `E‖p̂ₙ − p*‖₂² ≤ 2(1 − 1/K)/L`. **The `m` cancels.** Sequencing each
locus more deeply buys nothing once loci are internally dependent; only adding
loci helps. This is the formal version of "the unit of information is the gene,
not the base pair."

### A scope limit none of these fixes removes

`Dependence.lean`, `Mixing.lean` and `Patterns.lean` all take a site process
`Y : ℕ → Ω → α` as given, which presupposes a **fixed alignment**. When the
alignment is itself a random variable the columns — and their number — are
random, and "the empirical frequency of site pattern `x`" is not a statistic of
the observed data at all: the data are unaligned sequences. The pattern
sufficiency confirmed empirically against MrBayes above was verified under a
substitution-only model with no indel process, which is exactly the case where
the presupposition holds. Nothing here is stated for the joint model.

## The two convergence theorems, and what MrBayes does between them

Two results bracket phylogenetic MCMC convergence.

**Mossel & Vigoda** (*Ann. Appl. Probab.* **16** (2006) 2215–2234), Theorem 1. Data
from a mixture `0.5(D₁ + D₂)` of two 5-taxon trees, `T₁ = ((1,2),3),(4,5)` and
`T₂ = ((1,5),3),(2,4)`, with leaf edges of mutation probability `a²` and internal
edges `a`. For the **Metropolis** chains on topologies built from NNI, SPR or TBR,
with ε-regular priors, `T_mix ≥ c·exp(cN)` in the number of characters `N`.

**Štefankovič & Vigoda** (*SIAM J. Discrete Math.* **25** (2011) 1194–1211),
Theorem 1.1. Homogeneous data from a single tree, any reversible 4-state model,
branch lengths `t*_e ∈ (α_min·ε, ε)`. For `N > N₀` characters the **heat bath SPR**
chain has `T_mix ≤ 50n`, with probability `> 1 − exp(−√N)`.

### Branch length is not what separates them

Both assume short branches, and Štefankovič & Vigoda say so of the whole
literature: *all of these results require that the branch lengths are sufficiently
small so that only the dominant terms of the likelihood function need to be
considered*. Two differences remain, and **no paper varies one while holding the
other fixed**:

| | Mossel & Vigoda 2006 | Štefankovič & Vigoda 2011 |
|---|---|---|
| data | mixture of two trees | single tree |
| operator | **Metropolis** NNI/SPR/TBR | **heat bath** SPR |
| taxa | `n = 5` | any `n` |
| sites | any `N` | `N > N₀`, **`N₀` exponential in `n`** |
| result | `T_mix ≥ c·e^{cN}` | `T_mix ≤ 50n` |

Two further things deserve emphasis. `N₀` being exponential in `n` means the
fast-mixing guarantee needs exponentially many sites in the number of taxa — the
authors note Steel & Székely's comparable requirement. And the proof works because
*the leading term of the maximum likelihood function is the maximum parsimony
score* (their abstract; first observed by Felsenstein). **MCMC provably mixes fast
precisely in the regime where the likelihood degenerates to parsimony** — which
connects to the Tuffley & Steel (1997) result already formalized here.

### The operator half, formalized

`MCMC.lean` now contains the mechanism. Every lower bound in that file carries a
Metropolis acceptance factor `min 1 (π y / π x)`, and that factor is what collapses
in a deep basin. A heat-bath update has none:

- `Orbits` — the partition a Gibbs update resamples within (for heat bath SPR, the
  trees reachable by regrafting one pruned subtree; the set is the same for every
  tree in it, which is what makes the update reversible).
- `heatBath`, `heatBath_isChain` — the kernel and its stationarity.
- `escapeRate_heatBath` — the one-step escape probability is the **share of `π`-weight
  that `Sᶜ` holds inside the current orbit**. A weight share, not a likelihood ratio.
- `heatBath_stay_le` — hence geometric escape. At the share `≥ 1/(5n)` that
  Štefankovič & Vigoda establish, escape takes `O(n)` steps — their `50n`.

So the two theorems are consistent with the bounds here, and the reason is
structural rather than numerical: nothing in this file bounds a chain that never
rejects.

### MrBayes sits on the Mossel–Vigoda side

MrBayes implements Metropolis topology moves, so it is the chain Mossel & Vigoda
analyze, not the one Štefankovič & Vigoda do. `scripts/mv_sv_regimes.py` generates
CFN data in both regimes (`a = 0.1`, `N = 1000`, 5 taxa, emitted as NEXUS
restriction data); `tests/regimes/` holds the inputs and summaries.

**The start-point test.** Same mixture data, same model, same 2,000,000
generations, one chain:

| start tree | reported posterior | distinct topologies in 20,001 samples | topology changes |
|---|---|---|---|
| `T₁` | **PP(T₁) = 1.000** | 1 | 0 |
| `T₂` | **PP(T₂) = 1.000** | 1 | 0 |

**These cannot both be correct.** At least one run reports `PP = 1.000` for a
topology whose posterior is nowhere near 1, and nothing within either run
distinguishes them. All five topology operators — ExtSPR, ExtTBR, NNI, ParsSPR,
ParsTBR, together 38% of proposals — accepted **0 of 760,000** topology proposals.
By the rule of three the per-proposal acceptance is `A < 3.9×10⁻⁶`, certifying at
least **666,667 generations** to a single topology change.

**The default safeguards do not catch it.** Run at MrBayes defaults — 2 independent
runs of 4 Metropolis-coupled chains each — on the same data:

- **ASDSF = 0.000047**, against a 0.01 convergence threshold. Textbook converged.
- Reported posterior: `T₂` at `1.000`, `T₁` at `0.000033`.

**And the homogeneous control looks identical.** Štefankovič–Vigoda-regime data
(single tree `T₁`) recovers `T₁` at `PP = 1.000` with 0 topology changes and 0%
acceptance on every operator — the same signature, and here it is *correct*,
because the posterior really is concentrated. So:

> 0% topology acceptance, ASDSF ≈ 0 and PP = 1.000 mean "converged" on
> homogeneous data and "confidently wrong" on mixture data, and the MrBayes output
> does not distinguish the two.

### What this does not show

- **Not** that the posterior "should" be `0.5/0.5` on `T₁` and `T₂`. The model is a
  single-tree model, so the data are misspecified and the KL projection `τ†` may
  legitimately favour one tree. The claim is only that the two runs contradict each
  other while both assert certainty.
- At `n = 5` the NNI, SPR and TBR **move sets coincide** (Mossel & Vigoda note this
  for fewer than six leaves). The five operators are five proposal distributions
  over the *same* neighbourhood graph, not five different connectivities, so this
  does not speak to larger `n`.
- Nothing here tests heat bath SPR, which is not implemented in MrBayes. The
  formalization above says what would change; it is not an experiment.
- Štefankovič & Vigoda's central open problem — whether a **pure** (single-tree)
  distribution exists for which NNI, SPR and TBR chains are *all* slow, which they
  suggest simulation could settle — is **not** answered here. The homogeneous run
  above is not a candidate: its posterior is a genuine point mass, so a frozen
  chain is correct behaviour rather than torpid mixing. A candidate needs
  substantial posterior mass on two topologies separated by a barrier under all
  three move sets.

## Formalizing Štefankovič–Vigoda, and extending it

Their Theorem 1.1 has three stages. The leading term of the maximum log-likelihood is a weighted
parsimony score `A T = ∑_{e∈E(T*)} α*_e · cut_{R(T*,e)} T` (their Lemma 2.1, an asymptotic expansion
in the branch-length scale `ε`). A combinatorial argument shows SPR moves greedily reduce it. Then a
short probabilistic step: a quantity bounded by `n` falls by at least one with probability at least
`1/(5n)`, giving expected hitting time `O(n)`, and Markov's inequality turns that into "reached
within `50n` steps with probability `9/10`".

Stage one is an asymptotic expansion. Its *mechanism* is now formalized, in `Parsimony.lean`,
though the expansion itself is not (see below). Stage three now is, in
`MCMC.lean`, in the general form it deserves — Mathlib has no Foster–Lyapunov or drift theorem, so
it is built from the sub-stochastic `stay` kernel already in that file:

| Result | Statement |
|---|---|
| `Drift P S Φ p` | the potential `Φ` falls by `≥ p` per step in expectation, counting exits from `S` as potential `0` |
| `stay_antitone`, `stay_le_of_le` | `stay` is non-increasing in the number of steps |
| **`sum_stay_le_of_drift`** | **expected time in `S` is `≤ Φ x / p`** (stated as `p · time ≤ Φ x`) |
| **`stay_le_of_drift`** | the Markov step: `T · p · stay P S T x ≤ Φ x` |
| **`drift_rate_le_of_trapped`** | the converse: a certified bottleneck caps the achievable drift rate |
| `FosterLyapunov`, `FosterLyapunov.drift` | the textbook condition `PW ≤ W - f + b·1_C`, and that it implies the killed form |
| **`sum_stay_le_of_fosterLyapunov`** | **Foster's criterion**: expected time to reach `C` is `≤ W x / p` |
| `GeomDrift`, **`stay_le_pow_of_geomDrift`** | contraction by `lam` per step gives `stay ≤ lam^t · W x` -- exponential, not polynomial |
| `HasDescent`, **`drift_of_hasDescent`** | a greedy descent in the move graph *is* a drift, at rate `q · d` |

`Drift` is stated for the *killed* chain -- the sum runs over `S`, so mass leaving `S` counts as
potential `0` -- because that is the form the induction wants. `FosterLyapunov` is the textbook
condition, summing over the whole space with an exceptional set `C`, and `FosterLyapunov.drift`
shows it implies the killed form, so Foster's criterion costs nothing extra. `stay_le_pow_of_geomDrift`
strictly generalizes `stay_le_pow`, which is the case `W ≡ 1`, `lam = 1 - δ`: a genuine potential
buys an exponential rate where only a polynomial one was available.

`drift_of_hasDescent` is the bridge between the two halves of a Štefankovič-Vigoda argument. Their
combinatorial contribution is that from any tree other than the generating one *some* SPR move
strictly reduces the parsimony score -- a statement about the move graph with no probability in it.
Given that, plus a lower bound `q` on the mass the kernel puts on each neighbour and the fact that
no reachable move raises the score, the chain drifts at rate `q · d`, and `sum_stay_le_of_drift`
finishes. Their section 2.4 performs this step by hand.

Three ways this is more than a transcription.

- **The potential need not be monotone.** Their combinatorial lemmas must rule out moves that
  increase the score (Lemma 7 bounds `A T'` from below when bad edges increase). `Drift` asks only
  that it fall *in expectation*, so increases are allowed provided they are paid for.
- **It does not mention the operator.** Their `50n` is for heat bath SPR. Nothing in these
  statements refers to heat bath, SPR, or trees: any chain admitting a potential with the drift
  property gets the conclusion, Metropolis NNI, SPR and TBR included. The mechanism is potential
  descent, not the move set. This is the half of the gap identified above that can be closed
  without new experiments.
- **It runs backwards.** `drift_rate_le_of_trapped` turns a certified bottleneck — what the rest of
  `MCMC.lean` produces — into an upper bound on the drift rate *any* Lyapunov function can achieve.
  So a certified barrier does not merely fall outside their theorem; it rules out a proof of their
  kind in that region, because the Lyapunov function such a proof needs cannot exist. The barrier
  bounds and the fast-mixing bounds are two readings of one quantity.

### Searching for their open problem

Section 4 asks whether a **pure** distribution exists — one generating tree, as against Mossel &
Vigoda's mixture of two — for which NNI, SPR and TBR chains are *all* torpidly mixing, and suggests
simulation could find one. `scripts/pure_search.py`, `scripts/pure_trap.py` and
`scripts/pure_report.py` run that search. Two constraints shape it.

`n ≥ 6`, because Mossel & Vigoda note the NNI, SPR and TBR move sets **coincide** below six leaves.
And the target is a trapping **local optimum**, not a bimodal posterior: with a correctly specified
model and pure data the posterior converges to a point mass on the generating tree, so bimodality
is unavailable — but torpid mixing is the maximum over *starting* states, so one bad start
suffices. Each run therefore activates exactly one topology move via MrBayes `propset`, and the
analysis model is the generating model, so any trapping found belongs to the pure landscape rather
than to misspecification.

**Result at 6 taxa: no trapping.** Of 20 configurations, 15 reach the generating tree from all six
starts; the other 5 — all with near-star internal branches — have diffuse posteriors (top topology
`PP ≈ 0.17`, 104 of 105 topologies visited, ~9,300 topology changes, 44% acceptance), which is
vigorous mixing with an unidentifiable truth, not a trap. That is expected at six taxa: 105
topologies, densely connected, with SPR neighbourhoods covering much of the space.

One positive sits inside that negative. In the regime *inside* Theorem 1.1's hypotheses, Metropolis
NNI/SPR/TBR also converge from every start, where Štefankovič & Vigoda proved it only for heat bath
SPR — one data point for the operator-independence the drift theorem above predicts.

**Result at 8 taxa: no trapping either, and the operators are indistinguishable.** 216 runs --
24 configurations x 3 operators (NNI, SPR, TBR, one activated per run via `propset`) x 3 starts,
`N = 5000`, 400,000 generations.

| operator | found generating tree | mean PP | mean acceptance | mean topologies | mean changes |
|---|---|---|---|---|---|
| NNI | 58/72 | 0.794 | 3.05% | 14.9 | 372 |
| SPR | 60/72 | 0.791 | 2.35% | 15.5 | 387 |
| TBR | 59/72 | 0.792 | 1.59% | 16.8 | 362 |

Not one run of the 216 both failed to reach the generating tree *and* failed to move: the three runs
with zero topology changes all started at or immediately reached the generating tree. The 14 or so
misses per operator are the diffuse near-star configurations again, not traps.

This **refutes a prediction recorded here before the sweep ran** -- that NNI would trap where SPR
and TBR would not, on the grounds that Štefankovič and Vigoda report trees where no NNI neighbour
strictly improves the parsimony score and say they are "uncertain as to whether Theorem 1.1 holds
for a Markov chain based on NNI transitions". At 8 taxa NNI is within noise of SPR and TBR on every
measure except acceptance rate, which falls in the order NNI > SPR > TBR exactly as the
aggressiveness of the moves predicts. A local optimum of the *score* evidently need not be a trap
for the *chain*, because the chain is not a greedy optimizer: it accepts uphill moves.

That is a second data point for the operator-independence the drift theorem above predicts, and it
is the sense in which these negative results are informative rather than merely inconclusive. What
they do **not** establish is that no bad example exists -- only that none appears at 6 or 8 taxa in
the configurations swept, which is where the move sets first differ and where exhaustive search is
still cheap.

## Pruning

Four pairs of theorems were duplicated: a general correlation-decay version in `Mixing.lean` and a
strictly weaker lag-`D` version in `Dependence.lean`, each with its own full proof, even though
`LagIndep.corrDecay` and `inflation_lagProfile_le` reduce one to the other in two lines.

The weaker proofs are gone. `integral_sq_sum_centered_le`, `integral_sq_empFreq_le`,
`integral_sum_sq_empFreq_le` and `topology_error_bound` keep their names and statements — the
alphabet instances and the published write-up depend on them — but are now corollaries, stated next
to the general versions in `Mixing.lean`. `Dependence.lean` keeps the hypotheses and the
second-moment infrastructure, and dropped from 497 to 243 lines; `measurable_sum_sq_empFreq`, used
only by the deleted proof, is gone. Total Lean fell from 3322 to 3285 lines while gaining the ~170
lines of drift theory above.

`tvDist_tilt_le_tanh` was **kept** despite being weaker than `tilt_le_of_odds`. It is the sharp
bound in total variation, the odds bound is sharp per event, and neither is a restatement of the
other; the comparison above is part of the argument rather than a redundancy.

## The parsimony dominance mechanism (`Parsimony.lean`)

Štefankovič and Vigoda's Lemma 2.1 expands the likelihood as the branch-length scale `ε → 0` and
reads off a weighted parsimony score; their abstract credits the observation to Felsenstein. The
expansion is model-specific and is not formalized. What makes it *work* is not model-specific at
all: the likelihood is a positive combination of powers of `ε`, one per assignment of states to
internal nodes, with the exponent counting substitutions, and any such combination is pinned
between two multiples of its **smallest** exponent.

| Result | Statement |
|---|---|
| `sum_pow_le_total_mul` | `∑ cᵢ ε^{kᵢ} ≤ (∑ cᵢ) · ε^m` when every `kᵢ ≥ m` and `ε ≤ 1` |
| `mul_pow_le_sum_pow` | `(∑_{kᵢ = m} cᵢ) · ε^m ≤ ∑ cᵢ ε^{kᵢ}`, keeping the minimal terms |
| **`sum_pow_lt_of_exponent_lt`** | a strictly smaller minimal exponent gives a strictly larger sum, for every `ε < min 1 (A/D)` |

The last is the inference the expansion exists to license: **the smaller parsimony score wins the
likelihood comparison once branch lengths are short enough** — and the threshold is *explicit*,
`A / D`, the mass at the optimum over the competitor's total mass, rather than asymptotic. What
still separates this from Lemma 2.1 is identifying the exponents with substitution counts on a
tree, which is where the model enters.

Tuffley and Steel (1997) are the exact statement in the other direction: under no common mechanism
parsimony and likelihood agree for *all* branch lengths, not only short ones.

## Checked against Tau Ceti

Tau Ceti is a Lean 4 library downstream of Mathlib, AI-written under human-reviewed roadmaps. Its
`TauCeti/Probability/MarkovChain/` has substantial finite-chain theory, and some of it **overlaps
this repository**, which corrects a claim made earlier here that Mathlib's lack of a drift theorem
left this ground clear. Mathlib's lack is real; Tau Ceti's is not.

- `MeanHittingTime/Basic.lean` has `meanHittingTime_dirac_le`: any `h` with `1 + ∫ h dκ x ≤ h x` off
  `A` dominates `E_x τ_A`. That **is** Foster's criterion for hitting times, on general measurable
  spaces in `ENNReal`, though the file never uses the words drift or Foster-Lyapunov. So
  `sum_stay_le_of_fosterLyapunov` above should be read as the finite, real-valued, killed-kernel
  case of something already formalized, not as new ground.
- `Bottleneck.lean` has the bottleneck ratio and `⌈1/(4Φ*)⌉ ≤ t_mix(1/4)`; `Cheeger.lean` has
  `Φ*²/2 ≤ gap ≤ 2Φ*`; `Mixing.lean` has `t_mix(ε) ≤ ⌈log₂ ε⁻¹⌉ · t_mix(1/4)` and Dobrushin
  contraction. These overlap the bottleneck machinery in `MCMC.lean`.

What was **not** found there: any theorem for a killed or sub-stochastic kernel, geometric drift in
general form, or a converse bounding the achievable drift rate from a bottleneck. So
`stay_le_pow_of_geomDrift`, `drift_rate_le_of_trapped` and the `stay`-kernel development stand.
This is not an exhaustive check — `Recurrence.lean`, `Returns.lean`, `Stationary.lean` and the
`Coupling/` tree were not opened.

**Taken as a dependency**, pinned to commit `e0c9948c`. Getting there took one wrong turn worth
recording. The obvious pin is the `v4.37.0-rc1` tag, whose `lean-toolchain` matches this
repository's exactly -- but **that tag contains none of the material above**. `Bottleneck.lean`,
`Cheeger.lean`, `Mixing.lean` and `MeanHittingTime/` are all newer than it, and exist only on
`main`, so pinning the tag would have added 748 MB and nothing else.

`lean-toolchain` has changed on `main` only twice since October, so every commit between
2026-11-20 and 2026-12-11 is on `v4.37.0-rc1`. The last one before the `v4.37.0-rc2` bump is
`e0c9948c`, which has all four modules, and a commit SHA is immutable -- so the objection about
tracking a moving branch applies to `rev = "master"` and not to this. Mathlib moves with it, to
`9a422c5b`, which is what Tau Ceti pins there; `build.sh` now uses this project's own
`lake env printenv LEAN_PATH` instead of borrowing `../HypermapTutte`'s, which pinned Mathlib at
`6ebcce37`.

The proofs here have now been checked against three Mathlib revisions -- `6ebcce37`, `31ce06ea` and
`9a422c5b` -- and all 80 audited declarations pass on each, with no `sorryAx`. Tau Ceti's modules
build from source at this pin (9,070 jobs, 421 oleans) because Reservoir indexes the project only
up to toolchain `v4.36.0-rc1` and its download cache will not serve a commit pin.

**Using them: the bridge (`TauCetiBridge.lean`).** Tau Ceti states these results for
`Kernel α α` with `Measure`; `MCMC.lean` is elementary finite matrices, `P : V → V → ℝ` with
`π : V → ℝ` on a `Fintype`, because that is what the phylogenetic arguments need and it keeps the
proofs free of measure theory. The bridge translates.

| Result | Statement |
|---|---|
| `toMeasure`, `toKernel` | the measure and kernel built from a weight vector and a transition matrix |
| `sum_smul_dirac_apply` | a sum of weighted Diracs on a finite set: only its points contribute |
| `toMeasure_real` | `(toMeasure π).real ↑A = ∑ x ∈ A, π x` |
| `isMarkovKernel_toKernel` | a stochastic matrix gives a Markov kernel |
| `setLIntegral_toMeasure` | `∫⁻ a in ↑A, f a ∂(toMeasure π) = ∑ x ∈ A, ofReal (π x) * f x` |
| **`compProd_prod_real`** | the edge measure of a product: `(π ⊗ₘ κ).real (↑A ×ˢ ↑B) = ∑_{A} ∑_{B} π x · P x y` |
| **`bottleneckRatioOf_eq`** | **`bottleneckRatioOf (toKernel P) (toMeasure π) ↑A = flowOut P π A / ∑_{A} π x`** |
| `lintegral_toMeasure` | the full integral, as a finite weighted sum |
| **`invariant_toKernel`** | **`IsChain.stat` is `Measure.bind (toMeasure π) (toKernel P) = toMeasure π`** |
| **`mixingTime_ge_of_flowOut_le`** | **`t_mix(ε) ≥ ⌈(1/2 - ε)/b⌉` from `flowOut P π A / ∑_A π ≤ b`** |

The last is the point. `MCMC.lean` bounds `flowOut P π S`, the equilibrium flow out of a region of
tree space, and Tau Ceti's `bottleneckRatioOf` is defined through the composition measure
`π ⊗ₘ κ`. They are the same number. So an upper bound on the flow out of a phylogenetic barrier is
an upper bound on Tau Ceti's `Φ(A)`, and through
`ceil_one_div_four_mul_bottleneckRatio_le_mixingTime` a lower bound on the mixing time -- their
theorem, applied to barriers estimated here.

Everything is stated for a `Finset` coerced to a `Set`, which both avoids a decidability
hypothesis on set membership and matches the `Finset`-indexed `flowOut`.

**The bound is end to end.** `invariant_toKernel` was the missing piece: `IsChain.stat`, which
reads `∑ₓ π x · P x y = π y`, is the same fact as `Measure.bind (toMeasure π) (toKernel P) =
toMeasure π`, which is the form Tau Ceti's theorems require. With it,
`mixingTime_ge_of_flowOut_le` turns a bound on the equilibrium flow out of a region of tree space
straight into `t_mix(ε) ≥ ⌈(1/2 - ε)/b⌉`, and nothing in its statement mentions kernels or
measures -- the bridge is internal to the proof.

It goes through Tau Ceti's `ceil_sub_div_le_mixingTime_of_bottleneckRatioOf_le`, which takes a
**single set** rather than the infimum `Φ⋆`. That choice matters here: a phylogenetic barrier is a
statement about one region of tree space, and a bound through `Φ⋆` would collapse to triviality
whenever some *other* region mixes freely, which is exactly the situation in the near-star
configurations above. Tau Ceti's own docstring makes the same point.

The theorem needs `∑ₓ π x = 1` as a hypothesis, since `IsChain` carries non-negativity and
stationarity but no normalization; the earlier results here never required it.

`MCMC.lean`'s own bottleneck machinery is kept rather than replaced: the bridge makes the two agree
rather than making either redundant, and the elementary arguments are what the phylogenetic
results run on.
