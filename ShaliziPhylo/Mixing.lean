/-
**Theorem 2 — Effective information under dependence.**

The correlation-decay theory, and the home of every bound that dependence between sites implies.
`CorrDecay Pr Y c` asks only that the covariance of `g(Yᵢ)` and `g(Yⱼ)` decay with `|i - j|`
according to a profile `c`; `inflation c n = c 0 + 2 ∑_{k<n} c k` is the long-run variance
inflation, and the effective sample size is `n / inflation`.

* `integral_sq_sum_centered_le_of_corrDecay` : `E[(∑_{i<n} centred)²] ≤ n · inflation c n · Var g`.
* `integral_sum_sq_empFreq_le_of_corrDecay`  : `E ‖p̂ₙ - p*‖₂² ≤ T (1 - 1/K) / n`, `K = |α|`.
* `topology_error_bound_of_corrDecay`        : if `θ†` beats every parameter off the topology
  class `A` by a per-site margin `Δ`, then
  `P(some θ ∉ A has likelihood ≥ θ†) ≤ 4 T (K-1) L² / (n Δ²)`.
* `empFreq_tendsto_ae_of_corrDecay`, `topological_consistency_of_corrDecay`,
  `topological_rate_of_corrDecay` : the strong law and its consequences.

Two profiles instantiate these.

* `lagProfile D` -- exact independence beyond lag `D`, with `inflation ≤ 2D + 1`.  This is what
  concatenated loci satisfy, and `integral_sq_sum_centered_le`, `integral_sum_sq_empFreq_le`,
  `topology_error_bound` and the alphabet instances are its corollaries.
* `geomProfile ρ` -- correlation decaying like `ρ^k`, with `inflation ≤ 1 + 2/(1 - ρ)`.  This is
  what a hidden Markov chain satisfies, an affine-gap indel process included, and no `lagProfile`
  does: such a process couples every pair of columns.

`integral_sum_sq_empFreq_le_loci` is the practical consequence: `L` loci of `m` sites give error
`≤ 2(1 - 1/K)/L`, in which `m` cancels, so only adding loci helps.
-/
import ShaliziPhylo.Dependence

open MeasureTheory ProbabilityTheory Filter Topology Real Set Finset

namespace ShaliziPhylo

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- Correlation decay of the site process with profile `c`. -/
def CorrDecay (Pr : Measure Ω) (Y : ℕ → Ω → α) (c : ℕ → ℝ) : Prop :=
  ∀ (g : α → ℝ) (i j : ℕ),
    ∫ ω, (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g) ∂Pr
      ≤ c (i - j + (j - i)) * gVar Pr Y g

/-- Long-run variance inflation factor up to `n`. -/
def inflation (c : ℕ → ℝ) (n : ℕ) : ℝ := c 0 + 2 * ∑ k ∈ Finset.Ico 1 n, c k

/-! ### Lag-`D` dependence is a special case -/

/-- The correlation profile of a lag-`D` process. -/
def lagProfile (D : ℕ) : ℕ → ℝ := fun k => if k ≤ D then 1 else 0

lemma lagProfile_nonneg (D : ℕ) : ∀ k, 0 ≤ lagProfile D k := by
  intro k; unfold lagProfile; split <;> norm_num

lemma LagIndep.corrDecay {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i))
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr) {D : ℕ} (hind : LagIndep Pr Y D) :
    CorrDecay Pr Y (lagProfile D) := by
  intro g i j
  by_cases hnear : i - j + (j - i) ≤ D
  · simp only [lagProfile, hnear, if_true, one_mul]
    exact integral_centered_mul_le g hY hid i j
  · simp only [lagProfile, hnear, if_false, zero_mul]
    rcases lt_or_ge (i + D) j with h | h
    · exact (integral_centered_mul_far g hY hid hind h).le
    · have h' : j + D < i := by omega
      rw [show (fun ω => (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g))
          = (fun ω => (g (Y j ω) - gMean Pr Y g) * (g (Y i ω) - gMean Pr Y g)) by
            funext ω; ring]
      exact (integral_centered_mul_far g hY hid hind h').le

lemma inflation_lagProfile_le (D n : ℕ) : inflation (lagProfile D) n ≤ 2 * D + 1 := by
  unfold inflation
  have h0 : lagProfile D 0 = 1 := by simp [lagProfile]
  rw [h0]
  have hs : ∑ k ∈ Finset.Ico 1 n, lagProfile D k ≤ D := by
    unfold lagProfile
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((Finset.Ico 1 n).filter (· ≤ D)).card ≤ (Finset.Icc 1 D).card := by
      apply Finset.card_le_card
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      omega
    rw [Nat.card_Icc] at this
    exact_mod_cast (this.trans (by omega))
  linarith

/-! ### Geometric mixing: the profile an indel process actually has

A lag-`D` profile is the wrong model for an indel process.  The affine-gap pairwise HMMs that
Redelings & Suchard (2005) use to put a prior on alignments -- the model behind BAli-Phy -- couple
*every* pair of columns: the correlation between two columns decays geometrically in their
separation but never becomes exactly zero.  So `LagIndep` fails for every `D`, and with it every
theorem in `Dependence.lean`.  `CorrDecay` with a geometric profile is the hypothesis such a
process does satisfy, and it still yields a finite variance inflation. -/

/-- The correlation profile of a geometrically mixing process, such as a hidden Markov chain. -/
def geomProfile (ρ : ℝ) : ℕ → ℝ := fun k => ρ ^ k

lemma geomProfile_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) : 0 ≤ geomProfile ρ k := pow_nonneg hρ k

/-- Partial geometric sums are bounded by `(1 - ρ)⁻¹`. -/
lemma geom_range_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have hlt : (0:ℝ) < 1 - ρ := by linarith
  rw [geom_sum_eq (by linarith : ρ ≠ 1)]
  have heq : (ρ ^ m - 1) / (ρ - 1) = (1 - ρ ^ m) / (1 - ρ) := by
    rw [← neg_sub ρ 1, ← neg_sub (ρ ^ m) 1, neg_div_neg_eq]
  rw [heq, div_le_iff₀ hlt]
  have hinv : (1 - ρ)⁻¹ * (1 - ρ) = 1 := inv_mul_cancel₀ (ne_of_gt hlt)
  nlinarith [pow_nonneg h0 m, hinv]

/-- **Geometric mixing gives a finite variance inflation.**  With correlations decaying like `ρ^k`
the long-run inflation is at most `1 + 2/(1 - ρ)`, so the effective sample size is at least
`n (1 - ρ)/(3 - ρ)`.

The sharp constant is `(1 + ρ)/(1 - ρ)`; the extra `2` here comes from bounding the tail sum by the
whole geometric series rather than by its shifted version, and is kept because it costs nothing in
the regime that matters (`ρ` close to `1`, where both behave like `2/(1 - ρ)`). -/
lemma inflation_geomProfile_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    inflation (geomProfile ρ) n ≤ 1 + 2 / (1 - ρ) := by
  have hlt : (0:ℝ) < 1 - ρ := by linarith
  have hsub : ∑ k ∈ Finset.Ico 1 n, geomProfile ρ k ≤ ∑ k ∈ Finset.range n, ρ ^ k := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (by omega) le_rfl)
      (fun k _ _ => pow_nonneg h0 k)
  have hg := geom_range_le h0 h1 n
  have h0' : geomProfile ρ 0 = 1 := by simp [geomProfile]
  unfold inflation
  rw [h0', div_eq_mul_inv]
  linarith

/-- The inflation factor is at least `1`: dependence can only cost information, never create it.
With `inflation_geomProfile_le` this pins the effective sample size `n / T` into
`[n (1 - ρ)/(3 - ρ), n]`. -/
lemma one_le_inflation_geom {ρ : ℝ} (h0 : 0 ≤ ρ) (n : ℕ) :
    1 ≤ inflation (geomProfile ρ) n := by
  have hnn : 0 ≤ ∑ k ∈ Finset.Ico 1 n, geomProfile ρ k :=
    Finset.sum_nonneg fun k _ => geomProfile_nonneg h0 k
  have h0' : geomProfile ρ 0 = 1 := by simp [geomProfile]
  unfold inflation
  rw [h0']
  linarith

/-! ### Variance inflation under correlation decay -/

lemma sum_profile_le (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) {n i : ℕ} (hi : i < n) :
    ∑ j ∈ range n, c (i - j + (j - i)) ≤ inflation c n := by
  have hsplit : ∀ j, c (i - j + (j - i))
      = (if j < i then c (i - j) else 0) + (if j = i then c 0 else 0)
        + (if i < j then c (j - i) else 0) := by
    intro j
    rcases lt_trichotomy j i with h | h | h
    · have e : j - i = 0 := by omega
      simp [h, h.ne, not_lt.2 h.le, e]
    · subst h; simp
    · have e : i - j = 0 := by omega
      simp [h, h.ne', not_lt.2 h.le, e]
  have himg : ∀ (f : ℕ → ℕ) (s : Finset ℕ), Set.InjOn f s → (∀ j ∈ s, f j ∈ Finset.Ico 1 n) →
      ∑ j ∈ s, c (f j) ≤ ∑ k ∈ Finset.Ico 1 n, c k := by
    intro f s hinj hmaps
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact hmaps j hj
    · intro k _ _; exact hc k
  have h1 : ∑ j ∈ range n, (if j < i then c (i - j) else 0) ≤ ∑ k ∈ Finset.Ico 1 n, c k := by
    rw [← Finset.sum_filter]
    apply himg
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
      try dsimp only at hab
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_Ico]; omega
  have h3 : ∑ j ∈ range n, (if i < j then c (j - i) else 0) ≤ ∑ k ∈ Finset.Ico 1 n, c k := by
    rw [← Finset.sum_filter]
    apply himg
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
      try dsimp only at hab
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_Ico]; omega
  have h2 : ∑ j ∈ range n, (if j = i then c 0 else 0) = c 0 := by
    rw [Finset.sum_ite_eq']; simp [hi]
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h2]
  unfold inflation
  linarith

section Moments

variable {Y : ℕ → Ω → α} (g : α → ℝ) (hY : ∀ i, Measurable (Y i))
  (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
include hY hid

/-- **Variance inflation under correlation decay.** -/
theorem integral_sq_sum_centered_le_of_corrDecay {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcd : CorrDecay Pr Y c) (n : ℕ) :
    ∫ ω, (∑ i ∈ range n, (g (Y i ω) - gMean Pr Y g)) ^ 2 ∂Pr
      ≤ n * inflation c n * gVar Pr Y g := by
  have hv := gVar_nonneg g hY hid
  calc ∫ ω, (∑ i ∈ range n, (g (Y i ω) - gMean Pr Y g)) ^ 2 ∂Pr
      = ∑ i ∈ range n, ∑ j ∈ range n,
          ∫ ω, (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g) ∂Pr := by
        rw [show (fun ω => (∑ i ∈ range n, (g (Y i ω) - gMean Pr Y g)) ^ 2)
            = (fun ω => ∑ i ∈ range n, ∑ j ∈ range n,
                (g (Y i ω) - gMean Pr Y g) * (g (Y j ω) - gMean Pr Y g)) by
              funext ω; rw [sq, Finset.sum_mul_sum]]
        rw [integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => integrable_centered_mul g hY hid i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => integrable_centered_mul g hY hid i j]
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, c (i - j + (j - i)) * gVar Pr Y g :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcd g i j
    _ ≤ ∑ _i ∈ range n, inflation c n * gVar Pr Y g := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_profile_le c hc (Finset.mem_range.1 hi)) hv
    _ = n * inflation c n * gVar Pr Y g := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Lag-`D` dependence, as a corollary.**  `inflation (lagProfile D) n ≤ 2D + 1`, so the general
bound specializes to `E[(∑_{i<n} (g(Yᵢ) - E g))²] ≤ (2D+1) · n · Var g`. -/
theorem integral_sq_sum_centered_le {D : ℕ} (hind : LagIndep Pr Y D) (n : ℕ) :
    ∫ ω, (∑ i ∈ range n, (g (Y i ω) - gMean Pr Y g)) ^ 2 ∂Pr
      ≤ (2 * D + 1) * n * gVar Pr Y g := by
  refine (integral_sq_sum_centered_le_of_corrDecay g hY hid (lagProfile_nonneg D)
    (LagIndep.corrDecay hY hid hind) n).trans ?_
  have hv := gVar_nonneg g hY hid
  have hinf := inflation_lagProfile_le D n
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  nlinarith [hv, hinf, hn0, mul_nonneg hn0 hv]

end Moments

/-! ### Theorem 2 under correlation decay -/

section Frequencies

variable {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
include hY hid

lemma card_pos_of_law : (0 : ℝ) < Fintype.card α := by
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := sum_trueLaw hY hid (Y := Y)
    simp at this
  exact_mod_cast Fintype.card_pos

theorem integral_sq_empFreq_le_of_corrDecay {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcd : CorrDecay Pr Y c) {T : ℝ} (hT : ∀ n, inflation c n ≤ T) {n : ℕ} (hn : 0 < n)
    (x : α) :
    ∫ ω, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ T * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [empFreq_sub_eq hY hid hn x, mul_pow]
  rw [integral_const_mul]
  have h := integral_sq_sum_centered_le_of_corrDecay (patInd x) hY hid hc hcd n
  have hv := gVar_nonneg (patInd x) hY hid
  rw [gVar_patInd hY hid] at h hv
  have h' : ∫ ω, (∑ i ∈ range n, (patInd x (Y i ω) - gMean Pr Y (patInd x))) ^ 2 ∂Pr
      ≤ n * T * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT n) hn'.le) hv)
  calc ((n : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ i ∈ range n, (patInd x (Y i ω) - gMean Pr Y (patInd x))) ^ 2 ∂Pr
      ≤ ((n : ℝ)⁻¹) ^ 2 * (n * T * (trueLaw Pr Y x * (1 - trueLaw Pr Y x))) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
    _ = T * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) / n := by field_simp

/-- **Theorem 2 (L² form) under correlation decay**:
`E ‖p̂ₙ - p*‖₂² ≤ T (1 - 1/K) / n`, so the effective number of independent sites is `n / T`. -/
theorem integral_sum_sq_empFreq_le_of_corrDecay {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcd : CorrDecay Pr Y c) {T : ℝ} (hT : ∀ n, inflation c n ≤ T) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ∑ x, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ T * (1 - 1 / (Fintype.card α : ℝ)) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK := card_pos_of_law hY hid
  have hT0 : 0 ≤ T := (hc 0).trans (by
    have := hT 0; unfold inflation at this; simpa using this)
  rw [integral_finsetSum _ fun x _ => integrable_sq_empFreq hY hid hn x]
  calc ∑ x, ∫ ω, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ ∑ x, T * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) / n :=
        Finset.sum_le_sum fun x _ => integral_sq_empFreq_le_of_corrDecay hY hid hc hcd hT hn x
    _ = T * (1 - ∑ x, trueLaw Pr Y x ^ 2) / n := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        congr 2
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_trueLaw hY hid, sq]
    _ ≤ T * (1 - 1 / (Fintype.card α : ℝ)) / n := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α)) (f := trueLaw Pr Y)
        rw [sum_trueLaw hY hid, Finset.card_univ] at hcs
        have h1 : 1 / (Fintype.card α : ℝ) ≤ ∑ x, trueLaw Pr Y x ^ 2 := by
          rw [div_le_iff₀ hK]; linarith
        apply div_le_div_of_nonneg_right _ hn'.le
        apply mul_le_mul_of_nonneg_left _ hT0
        linarith

/-- **Theorem 2 (topology-selection form) under correlation decay.** -/
theorem topology_error_bound_of_corrDecay {Θ : Type*} {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcd : CorrDecay Pr Y c) {T : ℝ} (hT : ∀ n, inflation c n ≤ T)
    (P : Θ → α → ℝ) {L : ℝ} (hL : ∀ θ x, |log (P θ x)| ≤ L) (A : Set Θ) (θd : Θ) {Δ : ℝ}
    (hΔ : 0 < Δ)
    (hmargin : ∀ θ ∉ A, siteLL P (trueLaw Pr Y) θ + Δ ≤ siteLL P (trueLaw Pr Y) θd)
    {n : ℕ} (hn : 0 < n) :
    Pr.real {ω | ∃ θ ∉ A, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ 4 * T * (Fintype.card α - 1) * L ^ 2 / (n * Δ ^ 2) := by
  set K : ℝ := (Fintype.card α : ℝ)
  set S : Ω → ℝ := fun ω => ∑ x, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (0 : ℝ) < K := card_pos_of_law hY hid
  have hSnn : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hSi : Integrable S Pr :=
    integrable_finsetSum _ fun x _ => integrable_sq_empFreq hY hid hn x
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
  have hint : ∫ ω, (K * L ^ 2) * S ω ∂Pr ≤ (K * L ^ 2) * (T * (1 - 1 / K) / n) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_sum_sq_empFreq_le_of_corrDecay hY hid hc hcd hT hn) (by positivity)
  have hΔ4 : 0 < Δ ^ 2 / 4 := by positivity
  calc Pr.real {ω | ∃ θ ∉ A, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ Pr.real {ω | Δ ^ 2 / 4 ≤ (K * L ^ 2) * S ω} := measureReal_mono hsub
    _ ≤ (K * L ^ 2) * (T * (1 - 1 / K) / n) / (Δ ^ 2 / 4) := by
        rw [le_div_iff₀ hΔ4, mul_comm]; linarith
    _ = 4 * T * (K - 1) * L ^ 2 / (n * Δ ^ 2) := by
        field_simp

/-! ### Lag-`D` dependence as a corollary

`LagIndep.corrDecay` and `inflation_lagProfile_le` turn each bound above into its lag-`D` form with
`T = 2D + 1`.  These were once proved separately; they are corollaries. -/

/-- Lag-`D` form of `integral_sq_empFreq_le_of_corrDecay`. -/
theorem integral_sq_empFreq_le {D : ℕ} (hind : LagIndep Pr Y D) {n : ℕ} (hn : 0 < n) (x : α) :
    ∫ ω, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ (2 * D + 1) * (trueLaw Pr Y x * (1 - trueLaw Pr Y x)) / n :=
  integral_sq_empFreq_le_of_corrDecay hY hid (lagProfile_nonneg D)
    (LagIndep.corrDecay hY hid hind) (inflation_lagProfile_le D) hn x

/-- **Theorem 2 (L² form) under lag-`D` dependence**: `E ‖p̂ₙ - p*‖₂² ≤ (2D+1)(1 - 1/K)/n`, so the
data carry the information of only `n / (2D+1)` independent sites. -/
theorem integral_sum_sq_empFreq_le {D : ℕ} (hind : LagIndep Pr Y D) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ∑ x, (empFreq (fun i => Y i ω) n x - trueLaw Pr Y x) ^ 2 ∂Pr
      ≤ (2 * D + 1) * (1 - 1 / (Fintype.card α : ℝ)) / n :=
  integral_sum_sq_empFreq_le_of_corrDecay hY hid (lagProfile_nonneg D)
    (LagIndep.corrDecay hY hid hind) (inflation_lagProfile_le D) hn

/-- **Theorem 2 (topology-selection form) under lag-`D` dependence.** -/
theorem topology_error_bound {Θ : Type*} {D : ℕ} (hind : LagIndep Pr Y D) (P : Θ → α → ℝ) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L) (A : Set Θ) (θd : Θ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmargin : ∀ θ ∉ A, siteLL P (trueLaw Pr Y) θ + Δ ≤ siteLL P (trueLaw Pr Y) θd)
    {n : ℕ} (hn : 0 < n) :
    Pr.real {ω | ∃ θ ∉ A, loglik P (fun i => Y i ω) n θd ≤ loglik P (fun i => Y i ω) n θ}
      ≤ 4 * (2 * D + 1) * (Fintype.card α - 1) * L ^ 2 / (n * Δ ^ 2) :=
  topology_error_bound_of_corrDecay hY hid (lagProfile_nonneg D)
    (LagIndep.corrDecay hY hid hind) (inflation_lagProfile_le D) P hL A θd hΔ hmargin hn

end Frequencies

/-! ### Blocks, loci and alphabets -/

section Blocks

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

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


/-- Number of site patterns on `N` taxa. -/
lemma card_patterns (A : Type*) [Fintype A] [DecidableEq A] (N : ℕ) :
    Fintype.card (Fin N → A) = Fintype.card A ^ N := by simp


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


end Blocks

/-! ### Strong law from a linear variance bound -/

lemma half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.2 hx
  linarith

/-- **Strong law of large numbers from a linear variance bound** for nonnegative bounded
summands (no independence needed): geometric subsequences, Chebyshev, Borel–Cantelli and
monotone interpolation. -/
theorem ae_tendsto_avg_of_var_le (Z : ℕ → Ω → ℝ) (hZm : ∀ i, Measurable (Z i))
    (hZ0 : ∀ i ω, 0 ≤ Z i ω) (hZ1 : ∀ i ω, Z i ω ≤ 1) (p C : ℝ)
    (hvar : ∀ n : ℕ, ∫ ω, (∑ i ∈ range n, Z i ω - n * p) ^ 2 ∂Pr ≤ C * n) :
    ∀ᵐ ω ∂Pr, Tendsto (fun n : ℕ => (∑ i ∈ range n, Z i ω) / n) atTop (𝓝 p) := by
  set cs : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1) with hcs
  have cone : ∀ k, 1 < cs k := by
    intro k
    have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    simp only [hcs]; linarith
  have clim : Tendsto cs atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)
    simpa [hcs] using this
  -- for each `c > 1` and `ε = 1/(m+1)`: eventually a.s. the subsequence average is within ε
  have key : ∀ k m : ℕ, ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ range ⌊cs k ^ n⌋₊, Z i ω) / ⌊cs k ^ n⌋₊ - p| < 1 / ((m : ℝ) + 1) := by
    intro k m
    set c := cs k
    have hc1 := cone k
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set N : ℕ → ℕ := fun n => ⌊c ^ n⌋₊
    have hNpos : ∀ n, (1 : ℝ) ≤ N n := fun n => by
      have : (1:ℝ) ≤ c ^ n := one_le_pow₀ hc1.le
      exact_mod_cast (Nat.one_le_floor_iff _).2 this
    set E : ℕ → Set Ω := fun n =>
      {ω | (ε * N n) ^ 2 ≤ (∑ i ∈ range (N n), Z i ω - N n * p) ^ 2}
    have hint : ∀ n : ℕ, Integrable (fun ω => (∑ i ∈ range n, Z i ω - n * p) ^ 2) Pr := by
      intro n
      refine integrable_of_abs_le (((Finset.measurable_sum _ fun i _ => hZm i).sub_const _).pow_const 2)
        (C := (n + n * |p|) ^ 2) fun ω => ?_
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc |∑ i ∈ range n, Z i ω - n * p| ≤ |∑ i ∈ range n, Z i ω| + |n * p| := abs_sub _ _
        _ ≤ n + n * |p| := by
          gcongr
          · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hZ0 i ω)]
            calc ∑ i ∈ range n, Z i ω ≤ ∑ _i ∈ range n, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => hZ1 i ω
              _ = n := by simp
          · rw [abs_mul, Nat.abs_cast]
    have hC : 0 ≤ C := by
      have := hvar 1
      have h0 : 0 ≤ ∫ ω, (∑ i ∈ range 1, Z i ω - (1 : ℕ) * p) ^ 2 ∂Pr :=
        integral_nonneg fun _ => sq_nonneg _
      push_cast at this h0
      linarith
    have hPE : ∀ n, Pr.real (E n) ≤ C / ε ^ 2 * (1 / c) ^ n * 2 := by
      intro n
      have hN := hNpos n
      have hm := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω => sq_nonneg (∑ i ∈ range (N n), Z i ω - N n * p))
        (hint (N n)) ((ε * N n) ^ 2)
      have hv := hvar (N n)
      have hpos : 0 < (ε * N n) ^ 2 := by positivity
      have h1 : Pr.real (E n) ≤ C / (ε ^ 2 * N n) := by
        rw [le_div_iff₀ (by positivity)]
        have : (ε * N n) ^ 2 * Pr.real (E n) ≤ C * N n := hm.trans hv
        nlinarith [measureReal_nonneg (μ := Pr) (s := E n)]
      have h2 : C / (ε ^ 2 * N n) ≤ C / ε ^ 2 * (1 / c) ^ n * 2 := by
        have hfl : c ^ n / 2 ≤ (N n : ℝ) := half_le_floor (one_le_pow₀ hc1.le)
        have hcn : 0 < c ^ n := pow_pos (by linarith) n
        calc C / (ε ^ 2 * N n) ≤ C / (ε ^ 2 * (c ^ n / 2)) :=
              div_le_div_of_nonneg_left hC (by positivity)
                (mul_le_mul_of_nonneg_left hfl (by positivity))
          _ = C / ε ^ 2 * (1 / c) ^ n * 2 := by
              field_simp
              rw [mul_assoc, ← mul_pow, mul_one_div_cancel (show c ≠ 0 by linarith), one_pow,
                mul_one]
      exact h1.trans h2
    have hsum : Summable fun n : ℕ => C / ε ^ 2 * (1 / c) ^ n * 2 := by
      have hg : Summable fun n : ℕ => (1 / c) ^ n :=
        summable_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).2 hc1)
      exact (hg.mul_left (C / ε ^ 2)).mul_right 2
    have htsum : ∑' n, Pr (E n) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, C / ε ^ 2 * (1 / c) ^ n * 2))
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← ofReal_measureReal (μ := Pr) (s := E n)]
      exact ENNReal.ofReal_le_ofReal (hPE n)
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    filter_upwards [hω] with n hn
    have hN := hNpos n
    simp only [E, Set.mem_setOf_eq, not_le] at hn
    have hlt : |∑ i ∈ range (N n), Z i ω - N n * p| < ε * N n := by
      exact abs_lt_of_sq_lt_sq hn (by positivity)
    rw [show (∑ i ∈ range (N n), Z i ω) / N n - p
        = (∑ i ∈ range (N n), Z i ω - N n * p) / N n by field_simp, abs_div,
      abs_of_pos (by linarith : (0:ℝ) < N n), div_lt_iff₀ (by linarith)]
    exact hlt
  have hall : ∀ᵐ ω ∂Pr, ∀ k m : ℕ, ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ range ⌊cs k ^ n⌋₊, Z i ω) / ⌊cs k ^ n⌋₊ - p| < 1 / ((m : ℝ) + 1) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; exact key k
  filter_upwards [hall] with ω hω
  refine tendsto_div_of_monotone_of_tendsto_div_floor_pow (fun n => ∑ i ∈ range n, Z i ω) p
    ?_ cs cone clim ?_
  · exact monotone_nat_of_le_succ fun n => by
      rw [Finset.sum_range_succ]; linarith [hZ0 n ω]
  · intro k
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n0, hn0⟩ := (hω k m).exists_forall_of_atTop
    exact ⟨n0, fun n hn => (hn0 n hn).trans hm⟩

/-! ### Theorem 1 under correlation decay -/

section Consistency

variable {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i)) (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
include hY hid

/-- **Strong law for pattern frequencies under correlation decay.** -/
theorem empFreq_tendsto_ae_of_corrDecay {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcd : CorrDecay Pr Y c) {T : ℝ} (hT : ∀ n, inflation c n ≤ T) :
    ∀ᵐ ω ∂Pr, ∀ x, Tendsto (fun t => empFreq (fun i => Y i ω) t x) atTop
      (𝓝 (trueLaw Pr Y x)) := by
  rw [ae_all_iff]
  intro x
  have hv := gVar_nonneg (patInd x) hY hid
  have hT0 : 0 ≤ T := (hc 0).trans (by
    have := hT 0; unfold inflation at this; simpa using this)
  have hlaw := ae_tendsto_avg_of_var_le (Pr := Pr) (fun i ω => patInd x (Y i ω))
    (fun i => (measurable_of_countable (patInd x)).comp (hY i))
    (fun i ω => by unfold patInd; split_ifs <;> norm_num)
    (fun i ω => by unfold patInd; split_ifs <;> norm_num)
    (trueLaw Pr Y x) (T * gVar Pr Y (patInd x)) (fun n => by
      have h := integral_sq_sum_centered_le_of_corrDecay (patInd x) hY hid hc hcd n
      have hrw : ∀ ω, ∑ i ∈ range n, patInd x (Y i ω) - n * trueLaw Pr Y x
          = ∑ i ∈ range n, (patInd x (Y i ω) - gMean Pr Y (patInd x)) := fun ω => by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          gMean_patInd hY hid]
      simp_rw [hrw]
      calc _ ≤ n * inflation c n * gVar Pr Y (patInd x) := h
        _ ≤ n * T * gVar Pr Y (patInd x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT n) (Nat.cast_nonneg _)) hv
        _ = T * gVar Pr Y (patInd x) * n := by ring)
  filter_upwards [hlaw] with ω hω
  refine hω.congr' (Eventually.of_forall fun t => ?_)
  show _ = empFreq (fun i => Y i ω) t x
  rw [empFreq_eq_avg, div_eq_inv_mul]
  rfl

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

/-- **Theorem 1 under correlation decay** (no blocks, no finite dependence range): if the
site process has summable correlation decay and every parameter outside the topology class `A`
has divergence rate at least `Δ > 0` above the optimum, the posterior probability of `A` tends to
`1` almost surely — for an arbitrary (misspecified) true marginal law. -/
theorem topological_consistency_of_corrDecay [IsFiniteMeasure μ]
    {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hcd : CorrDecay Pr Y c) {T : ℝ}
    (hT : ∀ n, inflation c n ≤ T)
    (P : Θ → α → ℝ) (hP : ∀ x, Measurable fun θ => P θ x) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L)
    {A : Set Θ} (hA : MeasurableSet A) {c₀ Δ : ℝ} (hΔ : 0 < Δ)
    (hE : IsEssInf μ (fun θ => -siteLL P (trueLaw Pr Y) θ) c₀)
    (hmargin : ∀ᵐ θ ∂μ.restrict Aᶜ, c₀ + Δ ≤ -siteLL P (trueLaw Pr Y) θ) :
    ∀ᵐ ω ∂Pr, Tendsto (fun t => post μ (loglik P (fun i => Y i ω)) t A) atTop (𝓝 1) := by
  filter_upwards [empFreq_tendsto_ae_of_corrDecay hY hid hc hcd hT] with ω hω
  exact post_tendsto_one (measurable_loglik hP _) (measurable_siteLL hP _).neg
    (uniformAEP_of_empFreq P _ _ hL hω) hE hA (by linarith) hmargin

/-- **Theorem 1, exact rate, under correlation decay.** -/
theorem topological_rate_of_corrDecay [IsFiniteMeasure μ]
    {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hcd : CorrDecay Pr Y c) {T : ℝ}
    (hT : ∀ n, inflation c n ≤ T)
    (P : Θ → α → ℝ) (hP : ∀ x, Measurable fun θ => P θ x) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L) {A : Set Θ} {c₀ cA : ℝ}
    (hE : IsEssInf μ (fun θ => -siteLL P (trueLaw Pr Y) θ) c₀)
    (hEA : IsEssInf (μ.restrict A) (fun θ => -siteLL P (trueLaw Pr Y) θ) cA) :
    ∀ᵐ ω ∂Pr, Tendsto (fun t : ℕ => log (post μ (loglik P (fun i => Y i ω)) t A) / t) atTop
      (𝓝 (-(cA - c₀))) := by
  filter_upwards [empFreq_tendsto_ae_of_corrDecay hY hid hc hcd hT] with ω hω
  exact tendsto_log_post (measurable_loglik hP _) (measurable_siteLL hP _).neg
    (uniformAEP_of_empFreq P _ _ hL hω) hE hEA

end Consistency

end ShaliziPhylo
