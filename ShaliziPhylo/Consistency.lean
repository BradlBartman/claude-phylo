/-
**Theorem 1 — Topological consistency under dependent sites and misspecification.**

Data: a random sequence of site patterns `Y i : Ω → α` that is
* identically distributed (common marginal law `p*`, which need NOT belong to the model), and
* `D`-dependent in the pairwise sense: `Y i ⟂ Y j` whenever `j > i + D`
  (codons: `D = 2`; independent blocks of length `b`: `D = b - 1`; i.i.d.: `D = 0`).

Model: the site-independent likelihood `∏ P θ (Y i)` with a prior `μ` on parameters
`θ` (topology + branch lengths, or anything else), `|log P θ x| ≤ L`.

Then almost surely the posterior probability of the topology `τ₀` tends to `1` as soon as every
parameter off `τ₀` has divergence rate at least `Δ > 0` above the optimum (Shalizi's `J > 0`),
and its log-mass decays at the exact rate `J(τ) = h(τ) - h*` (Shalizi Theorem 4).
`topological_consistency_robust` gives the misspecification radius: if the true pattern law is
within `‖p* - p₀‖₁ < κ / (2L)` of a law `p₀` under which `τ₀` has margin `κ`, consistency holds.

The almost-sure convergence of empirical pattern frequencies under `D`-dependence
(`empFreq_tendsto_ae`) is derived from Mathlib's Etemadi strong law applied to the `D + 1`
residue classes of sites.
-/
import ShaliziPhylo.Patterns

open MeasureTheory ProbabilityTheory Filter Topology Real Set Finset

namespace ShaliziPhylo

/-! ### Averages over residue classes -/

lemma sum_range_mul_eq (a : ℕ → ℝ) (r q : ℕ) :
    ∑ i ∈ range (r * q), a i = ∑ j ∈ range r, ∑ l ∈ range q, a (r * l + j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ]

/-- If the averages along each of the `r` residue classes converge to `p`, so does the overall
average (for `[0,1]`-valued sequences). -/
lemma tendsto_avg_of_residues (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    {r : ℕ} (hr : 0 < r) {p : ℝ}
    (h : ∀ j ∈ range r,
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ l ∈ range k, a (r * l + j)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, a i) atTop (𝓝 p) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq : Tendsto (fun n : ℕ => n / r) atTop atTop := Nat.tendsto_div_const_atTop hr.ne'
  have hT : Tendsto (fun n : ℕ => ∑ j ∈ range r,
      (((n / r : ℕ) : ℝ)⁻¹ * ∑ l ∈ range (n / r), a (r * l + j))) atTop (𝓝 (r * p)) := by
    have := tendsto_finsetSum (range r) (fun j hj => (h j hj).comp hq)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  have hqn : Tendsto (fun n : ℕ => ((n / r : ℕ) : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 (1 / r)) := by
    have hlow : Tendsto (fun n : ℕ => (1 : ℝ) / r - (n : ℝ)⁻¹) atTop (𝓝 (1 / r)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ) / r)).sub tendsto_inv_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (n : ℝ) < ((n / r : ℕ) : ℝ) * r + r := by
        have := Nat.lt_div_mul_add (a := n) hr
        exact_mod_cast this
      rw [sub_le_iff_le_add, show ((n / r : ℕ) : ℝ) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹
          = (((n / r : ℕ) : ℝ) + 1) / n by ring, div_le_div_iff₀ hr' hn']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : ((n / r : ℕ) : ℝ) * r ≤ n := by
        have := Nat.div_mul_le_self n r
        exact_mod_cast this
      rw [← div_eq_mul_inv, div_le_div_iff₀ hn' hr']
      linarith
  have hsplit : ∀ n : ℕ, ∑ i ∈ range (r * (n / r)), a i = ((n / r : ℕ) : ℝ) *
      ∑ j ∈ range r, (((n / r : ℕ) : ℝ)⁻¹ * ∑ l ∈ range (n / r), a (r * l + j)) := by
    intro n
    rw [sum_range_mul_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hq0 : n / r = 0
    · simp [hq0]
    · rw [mul_inv_cancel_left₀ (by exact_mod_cast hq0)]
  have hdec : ∀ n : ℕ, ∑ i ∈ range n, a i - ∑ i ∈ range (r * (n / r)), a i
      = ∑ i ∈ range (n % r), a (r * (n / r) + i) := by
    intro n
    have hsum : ∑ i ∈ range n, a i = ∑ i ∈ range (r * (n / r)), a i
        + ∑ i ∈ range (n % r), a (r * (n / r) + i) := by
      rw [← Finset.sum_range_add, Nat.div_add_mod]
    rw [hsum]
    ring
  have hR : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      (∑ i ∈ range n, a i - ∑ i ∈ range (r * (n / r)), a i)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ))
    · rw [hdec]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => ha0 _)
    · rw [hdec]
      have hs : ∑ i ∈ range (n % r), a (r * (n / r) + i) ≤ r := by
        calc ∑ i ∈ range (n % r), a (r * (n / r) + i) ≤ ∑ _i ∈ range (n % r), (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => ha1 _
          _ = (n % r : ℕ) := by simp
          _ ≤ r := by exact_mod_cast (Nat.mod_lt n hr).le
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
  have hlim := (hqn.mul hT).add hR
  rw [show 1 / (r : ℝ) * (r * p) + 0 = p by rw [add_zero]; field_simp] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  linear_combination (-(n : ℝ)⁻¹) * hsplit n

/-! ### Strong law for empirical pattern frequencies under `D`-dependence -/

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}

lemma empFreq_eq_avg (y : ℕ → α) (t : ℕ) (x : α) :
    empFreq y t x = (t : ℝ)⁻¹ * ∑ i ∈ range t, (if y i = x then (1 : ℝ) else 0) := by
  unfold empFreq patCount
  rw [Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
  simp

/-- The true marginal pattern law. -/
noncomputable def trueLaw (Pr : Measure Ω) (Y : ℕ → Ω → α) (x : α) : ℝ := Pr.real (Y 0 ⁻¹' {x})

/-- **Strong law under `D`-dependence.** -/
theorem empFreq_tendsto_ae [IsProbabilityMeasure Pr] (Y : ℕ → Ω → α) (hY : ∀ i, Measurable (Y i))
    (D : ℕ) (hind : ∀ i j, i + D < j → IndepFun (Y i) (Y j) Pr)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr) :
    ∀ᵐ ω ∂Pr, ∀ x, Tendsto (fun t => empFreq (fun i => Y i ω) t x) atTop
      (𝓝 (trueLaw Pr Y x)) := by
  rw [ae_all_iff]
  intro x
  set r := D + 1 with hrdef
  have hr : 0 < r := Nat.succ_pos D
  set g : α → ℝ := fun y => if y = x then 1 else 0 with hgdef
  have hg : Measurable g := by
    have : g = ({x} : Set α).indicator (fun _ => (1 : ℝ)) := by
      funext y; simp [hgdef, Set.indicator_apply]
    rw [this]
    exact measurable_const.indicator (measurableSet_singleton x)
  have hclass : ∀ j : ℕ, ∀ᵐ ω ∂Pr, Tendsto (fun k : ℕ => (k : ℝ)⁻¹ *
      ∑ l ∈ range k, g (Y (r * l + j) ω)) atTop (𝓝 (trueLaw Pr Y x)) := by
    intro j
    set Z : ℕ → Ω → ℝ := fun k ω => g (Y (r * k + j) ω) with hZdef
    have hZint : Integrable (Z 0) Pr := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (hg.comp (hY _)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      simp only [hZdef, hgdef]; split_ifs <;> simp
    have hZind : Pairwise fun k l => IndepFun (Z k) (Z l) Pr := by
      intro k l hkl
      have key : ∀ k l : ℕ, k < l → IndepFun (Z k) (Z l) Pr := by
        intro k l hlt
        have hlag : r * k + j + D < r * l + j := by
          have : r * (k + 1) ≤ r * l := Nat.mul_le_mul_left r hlt
          rw [hrdef] at this ⊢; nlinarith
        exact (hind _ _ hlag).comp hg hg
      rcases lt_or_gt_of_ne hkl with h | h
      · exact key k l h
      · exact (key l k h).symm
    have hZid : ∀ k, IdentDistrib (Z k) (Z 0) Pr Pr := fun k =>
      (((hid _).trans (hid _).symm).comp hg)
    have hslln := strong_law_ae Z hZint hZind hZid
    have hmean : Pr[Z 0] = trueLaw Pr Y x := by
      have h1 : Z 0 = (Y j ⁻¹' {x}).indicator (1 : Ω → ℝ) := by
        funext ω
        by_cases hx : Y j ω = x <;> simp [hZdef, hgdef, hx, Set.indicator_apply]
      rw [h1, integral_indicator_one ((hY j) (measurableSet_singleton x)), trueLaw,
        measureReal_def, measureReal_def,
        (hid j).measure_mem_eq (measurableSet_singleton x)]
    filter_upwards [hslln] with ω hω
    rw [← hmean]
    simpa [smul_eq_mul, hZdef] using hω
  have hall : ∀ᵐ ω ∂Pr, ∀ j : ℕ, Tendsto (fun k : ℕ => (k : ℝ)⁻¹ *
      ∑ l ∈ range k, g (Y (r * l + j) ω)) atTop (𝓝 (trueLaw Pr Y x)) := ae_all_iff.2 hclass
  filter_upwards [hall] with ω hω
  have := tendsto_avg_of_residues (fun i => g (Y i ω))
    (fun i => by simp only [hgdef]; split_ifs <;> norm_num)
    (fun i => by simp only [hgdef]; split_ifs <;> norm_num) hr (fun j _ => hω j)
  refine this.congr' (Eventually.of_forall fun t => ?_)
  show _ = empFreq (fun i => Y i ω) t x
  rw [empFreq_eq_avg]

/-! ### Essential infima -/

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

/-- Bounded functions have an essential infimum (in the `IsEssInf` sense). -/
lemma exists_isEssInf [NeZero μ] {h : Θ → ℝ} {B : ℝ} (hB : ∀ θ, |h θ| ≤ B) :
    ∃ c, IsEssInf μ h c := by
  set S := {a : ℝ | ∀ᵐ θ ∂μ, a ≤ h θ}
  have hne : (-B) ∈ S := ae_of_all _ fun θ => by linarith [neg_abs_le (h θ), hB θ]
  have hbdd : BddAbove S := ⟨B, fun a ha => by
    obtain ⟨θ, hθ⟩ := (show ∀ᵐ θ ∂μ, a ≤ h θ from ha).exists
    linarith [le_abs_self (h θ), hB θ]⟩
  refine ⟨sSup S, ?_, ?_⟩
  · obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup ⟨_, hne⟩ hbdd
    have : ∀ᵐ θ ∂μ, ∀ n, u n ≤ h θ := ae_all_iff.2 hu_mem
    filter_upwards [this] with θ hθ
    exact le_of_tendsto' hu_tend hθ
  · intro ε hε
    by_contra hcon
    push Not at hcon
    have h0 : μ {θ | h θ < sSup S + ε} = 0 := le_antisymm hcon zero_le
    have hmem : sSup S + ε ∈ S := by
      show ∀ᵐ θ ∂μ, sSup S + ε ≤ h θ
      rw [ae_iff]
      simpa [not_le] using h0
    linarith [le_csSup hbdd hmem]

/-- Essential infima move by at most the sup-distance between the functions. -/
lemma IsEssInf.le_add_of_abs_le {h h₀ : Θ → ℝ} {c c₀ δ : ℝ} (hE : IsEssInf μ h c)
    (hE₀ : IsEssInf μ h₀ c₀) (hd : ∀ θ, |h θ - h₀ θ| ≤ δ) : c ≤ c₀ + δ := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < c - c₀ - δ := by linarith
  have hpos := hE₀.pos _ hε
  have hnull : μ {θ | h θ < c} = 0 := by
    have := ae_iff.1 hE.ae_le
    simpa [not_le] using this
  have hsub : {θ | h₀ θ < c₀ + (c - c₀ - δ)} ⊆ {θ | h θ < c} := by
    intro θ hθ
    simp only [Set.mem_setOf_eq] at hθ ⊢
    linarith [(abs_le.1 (hd θ)).2]
  rw [measure_mono_null hsub hnull] at hpos
  exact lt_irrefl 0 hpos

/-! ### Theorem 1 -/

lemma post_tendsto_one [IsFiniteMeasure μ] {f : ℕ → Θ → ℝ} {h : Θ → ℝ}
    (hf : ∀ t, Measurable (f t)) (hh : Measurable h) (hU : UniformAEP f h) {c : ℝ}
    (hE : IsEssInf μ h c) {A : Set Θ} (hA : MeasurableSet A) {c' : ℝ} (hcc : c < c')
    (hAc : ∀ᵐ θ ∂μ.restrict Aᶜ, c' ≤ h θ) :
    Tendsto (fun t => post μ f t A) atTop (𝓝 1) := by
  have h0 := post_tendsto_zero hf hh hU hE hcc hAc
  have h1 : Tendsto (fun t => 1 - post μ f t Aᶜ) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine h1.congr' ?_
  filter_upwards [evidence_upper hf hU hE.ae_le one_pos, evidence_pos hf hh hU hE]
    with t hup hZ
  obtain ⟨hi, -⟩ := hup
  unfold post
  have hsplit : (∫ θ in A, exp (f t θ) ∂μ) + (∫ θ in Aᶜ, exp (f t θ) ∂μ) = evidence μ f t :=
    integral_add_compl hA hi
  rw [eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne', one_mul]
  linarith

lemma measurable_loglik {P : Θ → α → ℝ} (hP : ∀ x, Measurable fun θ => P θ x) (y : ℕ → α)
    (t : ℕ) : Measurable (loglik P y t) :=
  Finset.measurable_sum _ fun i _ => (hP (y i)).log

lemma measurable_siteLL {P : Θ → α → ℝ} (hP : ∀ x, Measurable fun θ => P θ x) (p : α → ℝ) :
    Measurable (siteLL P p) :=
  Finset.measurable_sum _ fun x _ => measurable_const.mul (hP x).log

/-- **Theorem 1 (topological consistency).** Dependent sites (`D`-dependence), arbitrary
(misspecified) true marginal law `p* = trueLaw Pr Y`.  If every parameter outside the
topology class `A` (e.g. `A = {θ | topology θ = τ₀}`) has divergence rate at least `Δ > 0` above
the prior-essential optimum `c`, the posterior probability of `A` tends to `1` almost surely. -/
theorem topological_consistency [IsProbabilityMeasure Pr] [IsFiniteMeasure μ]
    (P : Θ → α → ℝ) (hP : ∀ x, Measurable fun θ => P θ x) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (Y : ℕ → Ω → α) (hY : ∀ i, Measurable (Y i)) (D : ℕ)
    (hind : ∀ i j, i + D < j → IndepFun (Y i) (Y j) Pr)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
    {A : Set Θ} (hA : MeasurableSet A) {c Δ : ℝ} (hΔ : 0 < Δ)
    (hE : IsEssInf μ (fun θ => -siteLL P (trueLaw Pr Y) θ) c)
    (hmargin : ∀ᵐ θ ∂μ.restrict Aᶜ, c + Δ ≤ -siteLL P (trueLaw Pr Y) θ) :
    ∀ᵐ ω ∂Pr, Tendsto (fun t => post μ (loglik P (fun i => Y i ω)) t A) atTop (𝓝 1) := by
  filter_upwards [empFreq_tendsto_ae Y hY D hind hid] with ω hω
  exact post_tendsto_one (measurable_loglik hP _) (measurable_siteLL hP _).neg
    (uniformAEP_of_empFreq P _ _ hL hω) hE hA (by linarith) hmargin

/-- **Theorem 1, exact rate** (Shalizi's Theorem 4): almost surely
`(1/t) log Π_t(A) → -(c_A - c)`. -/
theorem topological_rate [IsProbabilityMeasure Pr] [IsFiniteMeasure μ]
    (P : Θ → α → ℝ) (hP : ∀ x, Measurable fun θ => P θ x) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (Y : ℕ → Ω → α) (hY : ∀ i, Measurable (Y i)) (D : ℕ)
    (hind : ∀ i j, i + D < j → IndepFun (Y i) (Y j) Pr)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
    {A : Set Θ} {c cA : ℝ}
    (hE : IsEssInf μ (fun θ => -siteLL P (trueLaw Pr Y) θ) c)
    (hEA : IsEssInf (μ.restrict A) (fun θ => -siteLL P (trueLaw Pr Y) θ) cA) :
    ∀ᵐ ω ∂Pr, Tendsto (fun t : ℕ => log (post μ (loglik P (fun i => Y i ω)) t A) / t) atTop
      (𝓝 (-(cA - c))) := by
  filter_upwards [empFreq_tendsto_ae Y hY D hind hid] with ω hω
  exact tendsto_log_post (measurable_loglik hP _) (measurable_siteLL hP _).neg
    (uniformAEP_of_empFreq P _ _ hL hω) hE hEA

lemma abs_siteLL_sub_le (P : Θ → α → ℝ) {L : ℝ} (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (p p₀ : α → ℝ) (θ : Θ) :
    |siteLL P p θ - siteLL P p₀ θ| ≤ L * ∑ x, |p x - p₀ x| := by
  rw [siteLL, siteLL, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hL θ x) (abs_nonneg _)

/-- **Theorem 1, misspecification radius.**  Let `p₀` be a reference pattern law (e.g. the
best model fit on the true topology) under which the topology class `A` has margin `κ`.  If the
true marginal law is within `‖p* - p₀‖₁ < κ / (2L)`, the posterior is still consistent for `A`
almost surely, under any `D`-dependence. -/
theorem topological_consistency_robust [IsProbabilityMeasure Pr] [IsFiniteMeasure μ]
    (P : Θ → α → ℝ) (hP : ∀ x, Measurable fun θ => P θ x) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (Y : ℕ → Ω → α) (hY : ∀ i, Measurable (Y i)) (D : ℕ)
    (hind : ∀ i j, i + D < j → IndepFun (Y i) (Y j) Pr)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr)
    {A : Set Θ} (hA : MeasurableSet A) (p₀ : α → ℝ) {c₀ κ : ℝ}
    (hE₀ : IsEssInf μ (fun θ => -siteLL P p₀ θ) c₀)
    (hmargin₀ : ∀ᵐ θ ∂μ.restrict Aᶜ, c₀ + κ ≤ -siteLL P p₀ θ)
    (hclose : 2 * (L * ∑ x, |trueLaw Pr Y x - p₀ x|) < κ) :
    ∀ᵐ ω ∂Pr, Tendsto (fun t => post μ (loglik P (fun i => Y i ω)) t A) atTop (𝓝 1) := by
  set δ := L * ∑ x, |trueLaw Pr Y x - p₀ x|
  have hμ : NeZero μ := ⟨fun h0 => by have := hE₀.pos 1 one_pos; simp [h0] at this⟩
  have hd : ∀ θ, |(-siteLL P (trueLaw Pr Y) θ) - (-siteLL P p₀ θ)| ≤ δ := fun θ => by
    rw [show -siteLL P (trueLaw Pr Y) θ - -siteLL P p₀ θ
      = -(siteLL P (trueLaw Pr Y) θ - siteLL P p₀ θ) by ring, abs_neg]
    exact abs_siteLL_sub_le P hL _ _ θ
  have hbound : ∀ θ, |-siteLL P (trueLaw Pr Y) θ| ≤ L * ∑ x, |trueLaw Pr Y x| := fun θ => by
    have := abs_siteLL_sub_le P hL (trueLaw Pr Y) 0 θ
    simpa [siteLL] using this
  obtain ⟨c, hE⟩ := exists_isEssInf (μ := μ) hbound
  have hcc₀ : c ≤ c₀ + δ := hE.le_add_of_abs_le hE₀ hd
  have hmargin : ∀ᵐ θ ∂μ.restrict Aᶜ, c + (κ - 2 * δ) ≤ -siteLL P (trueLaw Pr Y) θ := by
    filter_upwards [hmargin₀] with θ hθ
    linarith [(abs_le.1 (hd θ)).1]
  exact topological_consistency P hP hL Y hY D hind hid hA (by linarith) hE hmargin

end ShaliziPhylo
