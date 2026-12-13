/-
**Dependence: the site process and its second moments.**

Infrastructure for `Mixing.lean`, which holds the theorems.  Sites `Y i : Ω → α` with a common
marginal law, the centred statistics `gMean` / `gVar`, the empirical pattern frequencies, and the
two independence hypotheses:

* `LagIndep Pr Y D`   : `Y i ⟂ Y j` whenever `j > i + D`.
* `BlockIndep Pr Y m` : blocks of `m` characters, independent across blocks; this gives
  `LagIndep` with `D = m - 1` (`BlockIndep.lagIndep`).

The bounds these hypotheses imply are **not** here.  They are corollaries of the correlation-decay
theorems in `Mixing.lean` -- `integral_sq_sum_centered_le`, `integral_sum_sq_empFreq_le` and
`topology_error_bound` are proved there from the general versions, via `LagIndep.corrDecay` and
`inflation_lagProfile_le`, rather than separately.

**Scope.**  `LagIndep` says sites separated by more than `D` are *exactly* independent.  That holds
for concatenated loci -- each locus a block -- which is the dependence that matters for multi-locus
data under incomplete lineage sorting.

It does **not** hold for an indel process.  The affine-gap pairwise HMMs of Redelings & Suchard
(2005), behind BAli-Phy, couple every pair of columns with correlation decaying geometrically but
never reaching zero, so no `D` works.  Use `Mixing.geomProfile` there instead.

A deeper limitation applies to this file, `Patterns.lean` and `Mixing.lean` alike: all three take a
site process `Y : ℕ → Ω → α` as given, which presupposes a fixed alignment.  When the alignment is
itself a random variable the columns -- and their number -- are random, and "the empirical
frequency of site pattern `x`" is not a statistic of the observed data at all, since the data are
unaligned sequences.  Nothing here is stated for that case.
-/
import ShaliziPhylo.Consistency

open MeasureTheory ProbabilityTheory Filter Topology Real Set Finset

namespace ShaliziPhylo

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- Pairwise lag-`D` independence of the site process. -/
def LagIndep (Pr : Measure Ω) (Y : ℕ → Ω → α) (D : ℕ) : Prop :=
  ∀ i j, i + D < j → IndepFun (Y i) (Y j) Pr

/-- Sites come in consecutive blocks of length `m`, independent across blocks
(arbitrary dependence within a block, e.g. codons, `m = 3`). -/
def BlockIndep (Pr : Measure Ω) (Y : ℕ → Ω → α) (m : ℕ) : Prop :=
  ∀ i j, i / m ≠ j / m → IndepFun (Y i) (Y j) Pr

lemma BlockIndep.lagIndep {Y : ℕ → Ω → α} {m : ℕ} (hm : 0 < m) (h : BlockIndep Pr Y m) :
    LagIndep Pr Y (m - 1) := by
  intro i j hij
  apply h
  have h1 : i + m ≤ j := by omega
  have h2 : (i + m) / m ≤ j / m := Nat.div_le_div_right h1
  rw [Nat.add_div_right i hm] at h2
  omega

lemma integrable_of_abs_le {F : Ω → ℝ} (hF : Measurable F) {C : ℝ} (h : ∀ ω, |F ω| ≤ C) :
    Integrable F Pr :=
  Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using h ω)

/-! ### Second moments under lag-`D` independence -/

lemma card_near_le (D n i : ℕ) :
    ((range n).filter (fun j => ¬ (i + D < j) ∧ ¬ (j + D < i))).card ≤ 2 * D + 1 := by
  calc ((range n).filter (fun j => ¬ (i + D < j) ∧ ¬ (j + D < i))).card
      ≤ (Finset.Icc (i - D) (i + D)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        omega
    _ ≤ 2 * D + 1 := by rw [Nat.card_Icc]; omega


section Moments

variable (Pr) (Y : ℕ → Ω → α) (g : α → ℝ)

/-- Mean of `g` under the common marginal. -/
noncomputable def gMean : ℝ := ∫ ω, g (Y 0 ω) ∂Pr

/-- Variance of `g` under the common marginal. -/
noncomputable def gVar : ℝ := ∫ ω, (g (Y 0 ω) - gMean Pr Y g) ^ 2 ∂Pr

variable {Pr Y}
variable (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
include hY hid

lemma gVar_nonneg : 0 ≤ gVar Pr Y g := integral_nonneg fun _ => sq_nonneg _

lemma measurable_centered (i : ℕ) : Measurable fun ω => g (Y i ω) - gMean Pr Y g :=
  (measurable_of_countable (fun y => g y - gMean Pr Y g)).comp (hY i)

lemma abs_centered_le (i : ℕ) (ω : Ω) :
    |g (Y i ω) - gMean Pr Y g| ≤ ∑ y, |g y| + |gMean Pr Y g| :=
  (abs_sub _ _).trans (add_le_add
    (Finset.single_le_sum (fun y _ => abs_nonneg (g y)) (mem_univ (Y i ω))) le_rfl)

lemma integral_centered (i : ℕ) : ∫ ω, (g (Y i ω) - gMean Pr Y g) ∂Pr = 0 := by
  have hi : ∫ ω, g (Y i ω) ∂Pr = gMean Pr Y g :=
    ((hid i).comp (measurable_of_countable g)).integral_eq
  have hint : Integrable (fun ω => g (Y i ω)) Pr :=
    integrable_of_abs_le ((measurable_of_countable g).comp (hY i))
      (fun ω => Finset.single_le_sum (fun y _ => abs_nonneg (g y)) (mem_univ (Y i ω)))
  rw [integral_sub hint (integrable_const _), hi, integral_const, probReal_univ, one_smul,
    sub_self]

lemma integral_centered_sq (i : ℕ) :
    ∫ ω, (g (Y i ω) - gMean Pr Y g) ^ 2 ∂Pr = gVar Pr Y g :=
  ((hid i).comp (measurable_of_countable fun y => (g y - gMean Pr Y g) ^ 2)).integral_eq

lemma integrable_centered_mul (i j : ℕ) :
    Integrable (fun ω => (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g)) Pr := by
  refine integrable_of_abs_le ((measurable_centered g hY hid i).mul
    (measurable_centered g hY hid j)) (C := (∑ y, |g y| + |gMean Pr Y g|) ^ 2) fun ω => ?_
  rw [abs_mul, sq]
  exact mul_le_mul (abs_centered_le g hY hid i ω) (abs_centered_le g hY hid j ω)
    (abs_nonneg _) ((abs_nonneg _).trans (abs_centered_le g hY hid i ω))

lemma integral_centered_mul_far {D : ℕ} (hind : LagIndep Pr Y D) {i j : ℕ} (h : i + D < j) :
    ∫ ω, (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g) ∂Pr = 0 := by
  have hφ : Measurable fun y => g y - gMean Pr Y g := measurable_of_countable _
  have hij := (hind i j h).comp hφ hφ
  have := hij.integral_mul_eq_mul_integral
    (measurable_centered g hY hid i).aestronglyMeasurable
    (measurable_centered g hY hid j).aestronglyMeasurable
  simp only [Function.comp_def] at this
  rw [show (fun ω => (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g))
      = (fun ω => g (Y i ω) - gMean Pr Y g) * (fun ω => g (Y j ω) - gMean Pr Y g) from rfl,
    this, integral_centered g hY hid i, zero_mul]

lemma integral_centered_mul_le (i j : ℕ) :
    ∫ ω, (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g) ∂Pr ≤ gVar Pr Y g := by
  have hsq : ∀ k, Integrable (fun ω => (g (Y k ω) - gMean Pr Y g) ^ 2) Pr := fun k => by
    simpa [sq] using integrable_centered_mul g hY hid k k
  calc ∫ ω, (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g) ∂Pr
      ≤ ∫ ω, ((g (Y i ω) - gMean Pr Y g) ^ 2 + (g (Y j ω) - gMean Pr Y g) ^ 2) / 2 ∂Pr := by
        apply integral_mono (integrable_centered_mul g hY hid i j)
          (((hsq i).add (hsq j)).div_const 2)
        intro ω
        have := two_mul_le_add_sq (g (Y i ω) - gMean Pr Y g) (g (Y j ω) - gMean Pr Y g)
        simp only [Pi.add_apply]
        linarith
    _ = gVar Pr Y g := by
        rw [integral_div, integral_add (hsq i) (hsq j), integral_centered_sq g hY hid,
          integral_centered_sq g hY hid]
        ring

end Moments

/-! ### Empirical pattern frequencies -/

section Frequencies

variable {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
include hY hid

/-- Indicator of pattern `x`. -/
def patInd (x : α) : α → ℝ := fun y => if y = x then 1 else 0

lemma gMean_patInd (x : α) : gMean Pr Y (patInd x) = trueLaw Pr Y x := by
  have h1 : (fun ω => patInd x (Y 0 ω)) = (Y 0 ⁻¹' {x}).indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases hx : Y 0 ω = x <;> simp [patInd, hx, Set.indicator_apply]
  rw [gMean, h1, integral_indicator_one ((hY 0) (measurableSet_singleton x)), trueLaw]

lemma gVar_patInd (x : α) :
    gVar Pr Y (patInd x) = trueLaw Pr Y x * (1 - trueLaw Pr Y x) := by
  set p := trueLaw Pr Y x
  have hpt : ∀ ω, (patInd x (Y 0 ω) - p) ^ 2 = (1 - 2 * p) * patInd x (Y 0 ω) + p ^ 2 := by
    intro ω; by_cases hx : Y 0 ω = x <;> simp [patInd, hx] <;> ring
  have hint : Integrable (fun ω => patInd x (Y 0 ω)) Pr :=
    integrable_of_abs_le ((measurable_of_countable (patInd x)).comp (hY 0)) (C := 1) fun ω => by
      by_cases hx : Y 0 ω = x <;> simp [patInd, hx]
  rw [gVar, gMean_patInd hY hid, funext hpt, integral_add (hint.const_mul _)
    (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  have : ∫ ω, patInd x (Y 0 ω) ∂Pr = p := gMean_patInd hY hid x
  rw [this]; ring

lemma trueLaw_nonneg (x : α) : 0 ≤ trueLaw Pr Y x := measureReal_nonneg

lemma sum_trueLaw : ∑ x, trueLaw Pr Y x = 1 := by
  simp only [trueLaw, measureReal_def]
  rw [← ENNReal.toReal_sum (fun x _ => measure_ne_top _ _),
    sum_measure_preimage_singleton _ (fun y _ => (hY 0) (measurableSet_singleton y))]
  simp

lemma empFreq_sub_eq {n : ℕ} (hn : 0 < n) (x : α) (ω : Ω) :
    empFreq (fun i => Y i ω) n x - trueLaw Pr Y x
      = (n : ℝ)⁻¹ * ∑ i ∈ range n, (patInd x (Y i ω) - gMean Pr Y (patInd x)) := by
  rw [empFreq_eq_avg, gMean_patInd hY hid, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_sub]
  have : (n : ℝ)⁻¹ * (n * trueLaw Pr Y x) = trueLaw Pr Y x := by
    field_simp
  rw [this]
  rfl

lemma integrable_sq_empFreq {n : ℕ} (hn : 0 < n) (x : α) :
    Integrable (fun ω => (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2) Pr := by
  simp_rw [empFreq_sub_eq hY hid hn x, mul_pow]
  refine Integrable.const_mul ?_ _
  simp_rw [sq, Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_centered_mul (patInd x) hY hid i j

end Frequencies

/-! ### Topology-selection error -/

section Selection

variable {Θ : Type*}

lemma sq_dev_le (P : Θ → α → ℝ) {L : ℝ} (hL : ∀ θ x, |log (P θ x)| ≤ L) (y : ℕ → α)
    (p : α → ℝ) {n : ℕ} (hn : 0 < n) (θ : Θ) :
    (loglik P y n θ / n - siteLL P p θ) ^ 2
      ≤ (Fintype.card α * L ^ 2) * ∑ x, (empFreq y n x - p x) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [loglik_eq_mul_sum_empFreq, mul_div_cancel_left₀ _ hn', siteLL, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun x _ => sq_nonneg _)
  calc ∑ x, log (P θ x) ^ 2 ≤ ∑ _x : α, L ^ 2 := Finset.sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL θ x) 2
    _ = Fintype.card α * L ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
include hY hid

end Selection

/-! ### Alphabets for site patterns -/

/-- Nucleotides. -/
abbrev Nucleotide := Fin 4
/-- Amino acids. -/
abbrev AminoAcid := Fin 20
/-- Foldseek 3Di structural alphabet. -/
abbrev ThreeDi := Fin 20

end ShaliziPhylo
