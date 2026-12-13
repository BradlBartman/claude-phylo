/-
**Theorem 2 — Effective information under dependence.**

Sites `Y i : Ω → α` with a common marginal law and pairwise lag-`D` independence
(`Y i ⟂ Y j` whenever `j > i + D`).  Blocks of `m` dependent characters that are independent
across blocks satisfy this with `D = m - 1` (`BlockIndep.lagIndep`).

* `integral_sq_sum_centered_le` : `E[(∑_{i<n} (g(Yᵢ) - E g))²] ≤ (2D+1) · n · Var g`
  (long-run variance inflation at most `2D + 1`).
* `integral_sum_sq_empFreq_le`  : `E ‖p̂ₙ - p*‖₂² ≤ (2D+1)(1 - 1/K) / n`, `K = |α|`.
  So the data carry the information of only `n / (2D + 1)` independent sites.
* `topology_error_bound`        : if the best parameter `θ†` beats every parameter off the
  topology class `A` by a per-site margin `Δ`, then
  `P(some θ ∉ A has likelihood ≥ θ†) ≤ 4 (2D+1)(K-1) L² / (n Δ²)`.
* Alphabet instances: site patterns on `N` taxa over nucleotides (`4^N` patterns), amino acids
  and Foldseek 3Di states (`20^N` patterns), for blocks of `m` dependent characters
  (factor `2m - 1`).

**Scope.**  `LagIndep` says sites separated by more than `D` are *exactly* independent.  That is
satisfied by concatenated loci -- each locus a block, `D = m - 1` -- which is what
`integral_sum_sq_empFreq_le_loci` below is about, and it is the dependence that matters for
multi-locus datasets under incomplete lineage sorting.

It is **not** satisfied by an indel process.  The affine-gap pairwise HMMs of Redelings & Suchard
(2005), behind BAli-Phy, couple every pair of columns with correlation decaying geometrically but
never reaching zero, so no `D` works and nothing in this file applies to a joint
alignment-and-phylogeny model.  Use `Mixing.geomProfile` and `Mixing.inflation_geomProfile_le`
there instead.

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

/-- **Variance inflation under lag-`D` dependence**: the partial sums of a bounded function of
the sites have second moment at most `(2D + 1) n σ²`. -/
theorem integral_sq_sum_centered_le {D : ℕ} (hind : LagIndep Pr Y D) (n : ℕ) :
    ∫ ω, (∑ i ∈ range n, (g (Y i ω) - gMean Pr Y g)) ^ 2 ∂Pr
      ≤ (2 * D + 1) * n * gVar Pr Y g := by
  have hv := gVar_nonneg g hY hid
  calc ∫ ω, (∑ i ∈ range n, (g (Y i ω) - gMean Pr Y g)) ^ 2 ∂Pr
      = ∫ ω, ∑ i ∈ range n, ∑ j ∈ range n,
          (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g) ∂Pr := by
        congr 1; funext ω; rw [sq, Finset.sum_mul_sum]
    _ = ∑ i ∈ range n, ∑ j ∈ range n,
          ∫ ω, (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g) ∂Pr := by
        rw [integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => integrable_centered_mul g hY hid i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => integrable_centered_mul g hY hid i j]
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n,
          (if ¬ (i + D < j) ∧ ¬ (j + D < i) then gVar Pr Y g else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs with hnear
        · exact integral_centered_mul_le g hY hid i j
        · rcases not_and_or.1 hnear with h | h
          · exact (integral_centered_mul_far g hY hid hind (not_not.1 h)).le
          · rw [show (fun ω => (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g))
                = (fun ω => (g (Y j ω) - gMean Pr Y g) * (g (Y i ω) - gMean Pr Y g)) by
                  funext ω; ring]
            exact (integral_centered_mul_far g hY hid hind (not_not.1 h)).le
    _ ≤ ∑ _i ∈ range n, ((2 * D + 1 : ℕ) : ℝ) * gVar Pr Y g := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near_le D n i) hv
    _ = (2 * D + 1) * n * gVar Pr Y g := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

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

/-- **Effective information (L² rate) for one pattern.** -/
theorem integral_sq_empFreq_le {D : ℕ} (hind : LagIndep Pr Y D) {n : ℕ} (hn : 0 < n) (x : α) :
    ∫ ω, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ (2 * D + 1) * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [empFreq_sub_eq hY hid hn x, mul_pow]
  rw [integral_const_mul]
  have := integral_sq_sum_centered_le (patInd x) hY hid hind n
  rw [gVar_patInd hY hid] at this
  calc ((n : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ i ∈ range n, (patInd x (Y i ω) - gMean Pr Y (patInd x))) ^ 2 ∂Pr
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((2 * D + 1) * n * (trueLaw Pr Y x * (1 - trueLaw Pr Y x))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = (2 * D + 1) * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) / n := by
        field_simp

lemma integrable_sq_empFreq {n : ℕ} (hn : 0 < n) (x : α) :
    Integrable (fun ω => (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2) Pr := by
  simp_rw [empFreq_sub_eq hY hid hn x, mul_pow]
  refine Integrable.const_mul ?_ _
  simp_rw [sq, Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_centered_mul (patInd x) hY hid i j

/-- **Theorem 2 (L² form).**  Under lag-`D` dependence the empirical pattern distribution
converges at rate `E ‖p̂ₙ - p*‖₂² ≤ (2D + 1)(1 - 1/K)/n`, `K = |α|` the number of site patterns:
the effective number of independent sites is `n / (2D + 1)`. -/
theorem integral_sum_sq_empFreq_le {D : ℕ} (hind : LagIndep Pr Y D) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ∑ x, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ (2 * D + 1) * (1 - 1 / (Fintype.card α : ℝ)) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (0 : ℝ) < Fintype.card α := by
    have : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := sum_trueLaw hY hid (Y := Y)
      simp at this
    exact_mod_cast Fintype.card_pos
  rw [integral_finsetSum _ fun x _ => integrable_sq_empFreq hY hid hn x]
  calc ∑ x, ∫ ω, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ ∑ x, (2 * D + 1) * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) / n :=
        Finset.sum_le_sum fun x _ => integral_sq_empFreq_le hY hid hind hn x
    _ = (2 * D + 1) * (1 - ∑ x, trueLaw Pr Y x ^ 2) / n := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        congr 2
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_trueLaw hY hid, sq]
    _ ≤ (2 * D + 1) * (1 - 1 / (Fintype.card α : ℝ)) / n := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α)) (f := trueLaw Pr Y)
        rw [sum_trueLaw hY hid, Finset.card_univ] at hcs
        have h1 : 1 / (Fintype.card α : ℝ) ≤ ∑ x, trueLaw Pr Y x ^ 2 := by
          rw [div_le_iff₀ hK]; linarith
        apply div_le_div_of_nonneg_right _ hn'.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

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

lemma measurable_sum_sq_empFreq (n : ℕ) :
    Measurable fun ω => ∑ x, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 := by
  refine Finset.measurable_sum _ fun x _ => ?_
  simp_rw [empFreq_eq_avg]
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (fun y : α => if y = x then (1 : ℝ) else 0)).comp (hY i))).sub_const _
    |>.pow_const 2

/-- **Concatenation: the rate is set by the number of loci, not the number of sites.**

`L` loci of `m` sites each, independent across loci, give `n = L * m` sites, but

`E ‖p̂ₙ - p*‖₂² ≤ (2m - 1)(1 - 1/K)/(L m) ≤ 2 (1 - 1/K)/L`.

The `m` cancels.  Sequencing each locus more deeply buys nothing once the loci are long enough to
be internally dependent; only adding loci helps.  This is the formal version of the familiar point
that under incomplete lineage sorting the unit of information is the gene, not the base pair. -/
theorem integral_sum_sq_empFreq_le_loci {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i))
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr) {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hblk : BlockIndep Pr Y m) :
    ∫ ω, ∑ x, (empFreq (fun i => Y i ω) (L * m) x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ 2 * (1 - 1 / (Fintype.card α : ℝ)) / L := by
  have hc : (0:ℝ) ≤ 1 - 1 / (Fintype.card α : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
    · rw [h]; norm_num
    · have h1 : (1:ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast h
      have : 1 / (Fintype.card α : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have h := integral_sum_sq_empFreq_le hY hid (BlockIndep.lagIndep hm hblk)
    (n := L * m) (by positivity)
  refine h.trans ?_
  have h1 : (1:ℕ) ≤ m := hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hcast]
  push_cast
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (L:ℝ) * (m:ℝ))]
  have hre : 2 * (1 - 1 / (Fintype.card α : ℝ)) / (L:ℝ) * ((L:ℝ) * (m:ℝ))
      = 2 * (1 - 1 / (Fintype.card α : ℝ)) * (m:ℝ) := by
    field_simp
  rw [hre]
  nlinarith [hc, hmr]

/-- **Theorem 2 (topology-selection form).**  Let `θ†` beat every parameter outside the topology
class `A` by per-site expected log-likelihood margin `Δ > 0` under the true marginal law.  Under
lag-`D` dependence, the probability that some parameter outside `A` attains at least the
likelihood of `θ†` after `n` sites is at most `4 (2D+1)(K-1) L² / (n Δ²)`. -/
theorem topology_error_bound {D : ℕ} (hind : LagIndep Pr Y D) (P : Θ → α → ℝ) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L) (A : Set Θ) (θd : Θ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmargin : ∀ θ ∉ A, siteLL P (trueLaw Pr Y) θ + Δ ≤ siteLL P (trueLaw Pr Y) θd)
    {n : ℕ} (hn : 0 < n) :
    Pr.real {ω | ∃ θ ∉ A, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ 4 * (2 * D + 1) * (Fintype.card α - 1) * L ^ 2 / (n * Δ ^ 2) := by
  set K : ℝ := (Fintype.card α : ℝ)
  set S : Ω → ℝ := fun ω => ∑ x, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (0 : ℝ) < K := by
    have : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := sum_trueLaw hY hid (Y := Y)
      simp at this
    show (0 : ℝ) < (Fintype.card α : ℝ)
    exact_mod_cast Fintype.card_pos (α := α)
  have hSm : Measurable S := measurable_sum_sq_empFreq hY hid n
  have hSnn : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hSi : Integrable S Pr :=
    integrable_finsetSum _ fun x _ => integrable_sq_empFreq hY hid hn x
  -- the bad event forces a large deviation of the empirical pattern law
  have hsub : {ω | ∃ θ ∉ A, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ⊆ {ω | Δ ^ 2 / 4 ≤ (K * L ^ 2) * S ω} := by
    rintro ω ⟨θ, hθA, hle⟩
    simp only [Set.mem_setOf_eq]
    set d1 := loglik P (fun i => Y i ω) n θ / n - siteLL P (trueLaw Pr Y) θ
    set d2 := loglik P (fun i => Y i ω) n θd / n - siteLL P (trueLaw Pr Y) θd
    have hle' : loglik P (fun i => Y i ω) n θd / n ≤ loglik P (fun i => Y i ω) n θ / n :=
      div_le_div_of_nonneg_right hle hn'.le
    have hgap : Δ ≤ d1 - d2 := by have := hmargin θ hθA; simp only [d1, d2]; linarith
    have h1 := sq_dev_le P hL (fun i => Y i ω) (trueLaw Pr Y) hn θ
    have h2 := sq_dev_le P hL (fun i => Y i ω) (trueLaw Pr Y) hn θd
    have hmax : Δ ^ 2 / 4 ≤ max (d1 ^ 2) (d2 ^ 2) := by
      rcases le_total (Δ / 2) d1 with h | h
      · exact le_max_of_le_left (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)
    exact hmax.trans (max_le h1 h2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω =>
    mul_nonneg (by positivity) (hSnn ω)) (hSi.const_mul (K * L ^ 2)) (Δ ^ 2 / 4)
  have hint : ∫ ω, (K * L ^ 2) * S ω ∂Pr ≤ (K * L ^ 2) * ((2 * D + 1) * (1 - 1 / K) / n) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_sum_sq_empFreq_le hY hid hind hn) (by positivity)
  have hΔ4 : 0 < Δ ^ 2 / 4 := by positivity
  calc Pr.real {ω | ∃ θ ∉ A, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ Pr.real {ω | Δ ^ 2 / 4 ≤ (K * L ^ 2) * S ω} := measureReal_mono hsub
    _ ≤ (K * L ^ 2) * ((2 * D + 1) * (1 - 1 / K) / n) / (Δ ^ 2 / 4) := by
        rw [le_div_iff₀ hΔ4, mul_comm]; linarith
    _ = 4 * (2 * D + 1) * (K - 1) * L ^ 2 / (n * Δ ^ 2) := by
        field_simp

end Selection

/-! ### Alphabets -/

/-- Nucleotides. -/
abbrev Nucleotide := Fin 4
/-- Amino acids. -/
abbrev AminoAcid := Fin 20
/-- Foldseek 3Di structural alphabet. -/
abbrev ThreeDi := Fin 20

/-- Number of site patterns on `N` taxa. -/
lemma card_patterns (A : Type*) [Fintype A] [DecidableEq A] (N : ℕ) :
    Fintype.card (Fin N → A) = Fintype.card A ^ N := by simp

section Alphabets

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- **Theorem 2 for blocks of `m` dependent characters over an alphabet `A`.**  Site patterns on
`N` taxa: the topology-selection error is at most
`4 (2m - 1)(|A|^N - 1) L² / (n Δ²)`. -/
theorem topology_error_bound_blocks {Θ : Type*} {Y : ℕ → Ω → (Fin N → A)}
    (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
    {m : ℕ} (hm : 0 < m) (hblock : BlockIndep Pr Y m)
    (P : Θ → (Fin N → A) → ℝ) {L : ℝ} (hL : ∀ θ x, |log (P θ x)| ≤ L) (S : Set Θ) (θd : Θ)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hmargin : ∀ θ ∉ S, siteLL P (trueLaw Pr Y) θ + Δ ≤ siteLL P (trueLaw Pr Y) θd)
    {n : ℕ} (hn : 0 < n) :
    Pr.real {ω | ∃ θ ∉ S, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ 4 * (2 * m - 1) * ((Fintype.card A : ℝ) ^ N - 1) * L ^ 2 / (n * Δ ^ 2) := by
  have h := topology_error_bound hY hid (hblock.lagIndep hm) P hL S θd hΔ hmargin hn
  rw [card_patterns] at h
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hm1] at h
  push_cast at h
  convert h using 3
  ring

/-- Nucleotide blocks (e.g. codons, `m = 3`): bound `4 (2m-1)(4^N - 1) L² / (n Δ²)`. -/
theorem topology_error_bound_nucleotide {Θ : Type*} {Y : ℕ → Ω → (Fin N → Nucleotide)}
    (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
    {m : ℕ} (hm : 0 < m) (hblock : BlockIndep Pr Y m)
    (P : Θ → (Fin N → Nucleotide) → ℝ) {L : ℝ} (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (S : Set Θ) (θd : Θ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmargin : ∀ θ ∉ S, siteLL P (trueLaw Pr Y) θ + Δ ≤ siteLL P (trueLaw Pr Y) θd)
    {n : ℕ} (hn : 0 < n) :
    Pr.real {ω | ∃ θ ∉ S, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ 4 * (2 * m - 1) * ((4 : ℝ) ^ N - 1) * L ^ 2 / (n * Δ ^ 2) := by
  simpa using topology_error_bound_blocks hY hid hm hblock P hL S θd hΔ hmargin hn

/-- Amino-acid blocks: bound `4 (2m-1)(20^N - 1) L² / (n Δ²)`. -/
theorem topology_error_bound_aminoAcid {Θ : Type*} {Y : ℕ → Ω → (Fin N → AminoAcid)}
    (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
    {m : ℕ} (hm : 0 < m) (hblock : BlockIndep Pr Y m)
    (P : Θ → (Fin N → AminoAcid) → ℝ) {L : ℝ} (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (S : Set Θ) (θd : Θ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmargin : ∀ θ ∉ S, siteLL P (trueLaw Pr Y) θ + Δ ≤ siteLL P (trueLaw Pr Y) θd)
    {n : ℕ} (hn : 0 < n) :
    Pr.real {ω | ∃ θ ∉ S, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ 4 * (2 * m - 1) * ((20 : ℝ) ^ N - 1) * L ^ 2 / (n * Δ ^ 2) := by
  simpa using topology_error_bound_blocks hY hid hm hblock P hL S θd hΔ hmargin hn

/-- Foldseek 3Di blocks: bound `4 (2m-1)(20^N - 1) L² / (n Δ²)`. -/
theorem topology_error_bound_threeDi {Θ : Type*} {Y : ℕ → Ω → (Fin N → ThreeDi)}
    (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
    {m : ℕ} (hm : 0 < m) (hblock : BlockIndep Pr Y m)
    (P : Θ → (Fin N → ThreeDi) → ℝ) {L : ℝ} (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (S : Set Θ) (θd : Θ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmargin : ∀ θ ∉ S, siteLL P (trueLaw Pr Y) θ + Δ ≤ siteLL P (trueLaw Pr Y) θd)
    {n : ℕ} (hn : 0 < n) :
    Pr.real {ω | ∃ θ ∉ S, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ 4 * (2 * m - 1) * ((20 : ℝ) ^ N - 1) * L ^ 2 / (n * Δ ^ 2) := by
  simpa using topology_error_bound_blocks hY hid hm hblock P hL S θd hΔ hmargin hn

end Alphabets

end ShaliziPhylo
