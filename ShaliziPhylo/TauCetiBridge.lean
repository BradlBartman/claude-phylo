/-
**Bridge: finite chains as kernels.**

`MCMC.lean` works with elementary finite data -- a transition matrix `P : V → V → ℝ` and a weight
vector `π : V → ℝ` on a `Fintype` -- because that is what the phylogenetic arguments need and it
keeps the proofs free of measure theory.  Tau Ceti states its Markov chain results for
`Kernel α α` with `Measure`, which is the right idiom for its generality but a different
representation.

This file builds the translation: `toMeasure` and `toKernel` turn the finite data into a measure
and a kernel, and the lemmas below compute them.  The goal is
`bottleneckRatioOf (toKernel P) (toMeasure π) A = flowOut P π A / ∑ x ∈ A, π x`, which identifies
Tau Ceti's bottleneck ratio with the quantity `MCMC.lean` bounds, so that its
`ceil_one_div_four_mul_bottleneckRatio_le_mixingTime` and `Cheeger` results apply to the barriers
estimated here.
-/
import Mathlib
import TauCeti.Probability.MarkovChain.Bottleneck
import ShaliziPhylo.MCMC

namespace ShaliziPhylo.Bridge

open MeasureTheory ProbabilityTheory ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The measure on a finite state space given by a weight vector. -/
noncomputable def toMeasure (π : V → ℝ) : Measure V :=
  Measure.sum (fun x => ENNReal.ofReal (π x) • Measure.dirac x)

/-- The kernel given by a transition matrix. -/
noncomputable def toKernel (P : V → V → ℝ) : Kernel V V :=
  Kernel.ofFunOfCountable (fun x => Measure.sum (fun y => ENNReal.ofReal (P x y) • Measure.dirac y))

/-- A sum of weighted Dirac measures, evaluated on a finite set: only its points contribute.
Stated for a `Finset` coerced to a `Set`, which both avoids a decidability hypothesis and matches
the `Finset`-indexed `flowOut` of `MCMC.lean`. -/
lemma sum_smul_dirac_apply (c : V → ℝ) (A : Finset V) :
    Measure.sum (fun x => ENNReal.ofReal (c x) • Measure.dirac x) (↑A : Set V)
      = ∑ x ∈ A, ENNReal.ofReal (c x) := by
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  have hoff : ∀ x ∈ Finset.univ, x ∉ A →
      (ENNReal.ofReal (c x) • Measure.dirac x) (↑A : Set V) = 0 := by
    intro x _ hx
    simp [Measure.dirac_apply, hx]
  rw [← Finset.sum_subset (Finset.subset_univ A) hoff]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [Measure.dirac_apply, hx]

@[simp] lemma toMeasure_apply (π : V → ℝ) (A : Finset V) :
    toMeasure π (↑A : Set V) = ∑ x ∈ A, ENNReal.ofReal (π x) :=
  sum_smul_dirac_apply π A

@[simp] lemma toKernel_apply (P : V → V → ℝ) (x : V) (A : Finset V) :
    toKernel P x (↑A : Set V) = ∑ y ∈ A, ENNReal.ofReal (P x y) :=
  sum_smul_dirac_apply (P x) A

/-- The measure of a set, as a real number: the total weight of its points. -/
lemma toMeasure_real (π : V → ℝ) (hπ : ∀ x, 0 ≤ π x) (A : Finset V) :
    (toMeasure π).real (↑A : Set V) = ∑ x ∈ A, π x := by
  rw [Measure.real, toMeasure_apply, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hπ x)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hπ x)

/-- `toKernel` of a stochastic matrix is a Markov kernel. -/
lemma isMarkovKernel_toKernel {P : V → V → ℝ} (hnn : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) : IsMarkovKernel (toKernel P) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have : (Set.univ : Set V) = (↑(Finset.univ : Finset V) : Set V) := by simp
  rw [this, toKernel_apply, ← ENNReal.ofReal_sum_of_nonneg (fun y _ => hnn x y), hrow x,
    ENNReal.ofReal_one]

/-- `toMeasure` is a finite measure, so it is `SFinite` and the `compProd` lemmas apply. -/
instance isFiniteMeasure_toMeasure (π : V → ℝ) : IsFiniteMeasure (toMeasure π) := by
  constructor
  rw [show (Set.univ : Set V) = (↑(Finset.univ : Finset V) : Set V) by simp, toMeasure_apply]
  exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.ofReal_lt_top

/-- Integrating over a finite set against a sum of weighted Diracs is a weighted finite sum. -/
lemma setLIntegral_toMeasure (π : V → ℝ) (A : Finset V) (f : V → ℝ≥0∞) :
    ∫⁻ a in (↑A : Set V), f a ∂(toMeasure π) = ∑ x ∈ A, ENNReal.ofReal (π x) * f x := by
  classical
  rw [toMeasure, Measure.restrict_sum_of_countable, lintegral_sum_measure, tsum_fintype]
  have hterm : ∀ x : V,
      ∫⁻ a, f a ∂((ENNReal.ofReal (π x) • Measure.dirac x).restrict (↑A : Set V))
        = ENNReal.ofReal (π x) * (if x ∈ A then f x else 0) := by
    intro x
    rw [Measure.restrict_smul, lintegral_smul_measure, restrict_dirac]
    by_cases hx : x ∈ A
    · rw [if_pos (by simpa using hx), if_pos hx, lintegral_dirac, smul_eq_mul]
    · rw [if_neg (by simpa using hx), if_neg hx]
      simp
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  have hoff : ∀ x ∈ Finset.univ, x ∉ A →
      ENNReal.ofReal (π x) * (if x ∈ A then f x else 0) = 0 := by
    intro x _ hx; simp [hx]
  rw [← Finset.sum_subset (Finset.subset_univ A) hoff]
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

/-- **The edge measure of a product of finite sets.**  This is the identity that ties Tau Ceti's
`bottleneckRatioOf`, defined through the composition measure `π ⊗ₘ κ`, to the elementary double
sum that `MCMC.lean` works with. -/
lemma compProd_prod_real {P : V → V → ℝ} {π : V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hπ : ∀ x, 0 ≤ π x) (hrow : ∀ x, ∑ y, P x y = 1) (A B : Finset V) :
    (toMeasure π ⊗ₘ toKernel P).real ((↑A : Set V) ×ˢ (↑B : Set V))
      = ∑ x ∈ A, ∑ y ∈ B, π x * P x y := by
  have : IsMarkovKernel (toKernel P) := isMarkovKernel_toKernel hP hrow
  rw [Measure.real, Measure.compProd_apply_prod A.measurableSet B.measurableSet]
  rw [setLIntegral_toMeasure]
  have hinner : ∀ x : V, ENNReal.ofReal (π x) * toKernel P x (↑B : Set V)
      = ENNReal.ofReal (∑ y ∈ B, π x * P x y) := by
    intro x
    rw [toKernel_apply, ← ENNReal.ofReal_sum_of_nonneg (fun y _ => hP x y),
      ← ENNReal.ofReal_mul (hπ x), Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => hinner x,
    ← ENNReal.ofReal_sum_of_nonneg
      (fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hπ x) (hP x y))]
  exact ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hπ x) (hP x y))

/-- **Tau Ceti's bottleneck ratio is this repository's `flowOut`, normalized.**

This is the point of the file.  `MCMC.lean` bounds `flowOut P π S` -- the equilibrium flow out of a
region of tree space -- and Tau Ceti's `bottleneckRatioOf` is defined through the composition
measure `π ⊗ₘ κ`.  They are the same number, so an upper bound on the flow out of a phylogenetic
barrier is an upper bound on Tau Ceti's `Φ(A)`, and hence, through
`ceil_one_div_four_mul_bottleneckRatio_le_mixingTime`, a lower bound on the mixing time. -/
theorem bottleneckRatioOf_eq {P : V → V → ℝ} {π : V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hπ : ∀ x, 0 ≤ π x) (hrow : ∀ x, ∑ y, P x y = 1) (A : Finset V) :
    (toKernel P).bottleneckRatioOf (toMeasure π) (↑A : Set V)
      = MCMC.flowOut P π A / ∑ x ∈ A, π x := by
  rw [Kernel.bottleneckRatioOf_def, toMeasure_real π hπ A, MCMC.flowOut]
  congr 1
  rw [show ((↑A : Set V))ᶜ = (↑(Aᶜ) : Set V) by simp]
  exact compProd_prod_real hP hπ hrow A Aᶜ

/-- The full integral against `toMeasure`, as a finite weighted sum. -/
lemma lintegral_toMeasure (π : V → ℝ) (f : V → ℝ≥0∞) :
    ∫⁻ a, f a ∂(toMeasure π) = ∑ x, ENNReal.ofReal (π x) * f x := by
  rw [← setLIntegral_univ,
    show (Set.univ : Set V) = (↑(Finset.univ : Finset V) : Set V) by simp,
    setLIntegral_toMeasure]

/-- **Stationarity in the kernel idiom.**  `IsChain.stat` says `∑ₓ π x · P x y = π y`; this is the
same fact as `Measure.bind (toMeasure π) (toKernel P) = toMeasure π`, which is what Tau Ceti's
theorems ask for.  Every set here is the coercion of a `Finset`, because `V` is a `Fintype`. -/
theorem invariant_toKernel {P : V → V → ℝ} {π : V → ℝ} (hC : MCMC.IsChain P π) :
    (toKernel P).Invariant (toMeasure π) := by
  classical
  have hP := hC.nonneg
  have hπ := hC.pi_nonneg
  refine Measure.ext fun s _ => ?_
  obtain ⟨A, rfl⟩ : ∃ A : Finset V, s = (↑A : Set V) :=
    ⟨Finset.univ.filter (fun x => x ∈ s), by ext x; simp⟩
  rw [Measure.bind_apply A.measurableSet (Kernel.measurable _).aemeasurable]
  simp only [toKernel_apply]
  rw [lintegral_toMeasure, toMeasure_apply]
  have hterm : ∀ x : V, ENNReal.ofReal (π x) * ∑ y ∈ A, ENNReal.ofReal (P x y)
      = ENNReal.ofReal (∑ y ∈ A, π x * P x y) := by
    intro x
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hP x y), ← ENNReal.ofReal_mul (hπ x),
      Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => hterm x,
    ← ENNReal.ofReal_sum_of_nonneg
      (fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hπ x) (hP x y)),
    Finset.sum_comm]
  rw [Finset.sum_congr rfl fun y _ => hC.stat y,
    ENNReal.ofReal_sum_of_nonneg (fun y _ => hπ y)]

/-- **End to end: a flow bound on a barrier is a mixing-time lower bound.**

`MCMC.lean` bounds `flowOut P π A`, the equilibrium flow out of a region of tree space.  This turns
such a bound into `t_mix(ε) ≥ ⌈(1/2 - ε)/b⌉` by way of Tau Ceti's
`ceil_sub_div_le_mixingTime_of_bottleneckRatioOf_le`, which takes a single set rather than the
infimum `Φ⋆` -- so the conclusion is not weakened to triviality when some *other* region of tree
space mixes freely.  Nothing in the statement mentions kernels or measures: the bridge is
internal. -/
theorem mixingTime_ge_of_flowOut_le {P : V → V → ℝ} {π : V → ℝ} (hC : MCMC.IsChain P π)
    (hsum : ∑ x, π x = 1) {A : Finset V} {b : ℝ}
    (h₀ : 0 < ∑ x ∈ A, π x) (h₁ : (∑ x ∈ A, π x) ≤ 1 / 2)
    (hb : MCMC.flowOut P π A / ∑ x ∈ A, π x ≤ b) (ε : ℝ) :
    (⌈(1 / 2 - ε) / b⌉₊ : ℕ∞) ≤ (toKernel P).mixingTime (toMeasure π) ε := by
  have hmk : IsMarkovKernel (toKernel P) := isMarkovKernel_toKernel hC.nonneg hC.row
  have hprob : IsProbabilityMeasure (toMeasure π) := by
    constructor
    rw [show (Set.univ : Set V) = (↑(Finset.univ : Finset V) : Set V) by simp, toMeasure_apply,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hC.pi_nonneg x), hsum, ENNReal.ofReal_one]
  have hreal : (toMeasure π).real (↑A : Set V) = ∑ x ∈ A, π x :=
    toMeasure_real π hC.pi_nonneg A
  refine Kernel.ceil_sub_div_le_mixingTime_of_bottleneckRatioOf_le (invariant_toKernel hC)
    (by rw [hreal]; exact h₀) (by rw [hreal]; exact h₁) ?_ ε
  rw [bottleneckRatioOf_eq hC.nonneg hC.pi_nonneg hC.row A]
  exact hb

end ShaliziPhylo.Bridge
