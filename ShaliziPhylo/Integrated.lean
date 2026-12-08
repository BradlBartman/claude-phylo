/-
Shalizi (2009), "Dynamics of Bayesian updating with dependent data and misspecified models",
deterministic (pathwise) core.

Shalizi's Assumption 3 (relative AEP) says that along the observed sample path
`(1/t) log R_t(θ) → -h(θ)`.  Assumptions 5–6 control how uniformly this holds through a sieve
`G_t`.  Here we take the sieve to be the whole space (`G_t = Θ`), i.e. we assume the
convergence is *uniform* in `θ`; this is exactly what the finite-pattern phylogenetic model
delivers (see `Patterns.lean`).  Under that assumption we prove, for a fixed sample path:

* `tendsto_log_evidence`   : `(1/t) log ∫ e^{f_t} dμ → -h*`         (Shalizi Lemma 3 + upper bound)
* `post_tendsto_zero`      : `Π_t(A) → 0` if `ess inf_A h > h*`     (Shalizi Theorem 3)
* `tendsto_log_post`       : `(1/t) log Π_t(A) → -(h(A) - h*)`      (Shalizi Theorem 4)
* `post_concentrates`      : `Π_t({h < h* + δ}) → 1`

Essential infima are handled through the characterization `IsEssInf` rather than `essInf`.
-/
import Mathlib

open MeasureTheory Filter Topology Real Set

namespace ShaliziPhylo

variable {Θ : Type*} [MeasurableSpace Θ]

/-- `c` is the `μ`-essential infimum of `h`: `h ≥ c` a.e. and every level set
`{h < c + ε}` has positive prior mass. -/
structure IsEssInf (μ : Measure Θ) (h : Θ → ℝ) (c : ℝ) : Prop where
  ae_le : ∀ᵐ θ ∂μ, c ≤ h θ
  pos : ∀ ε > 0, 0 < μ {θ | h θ < c + ε}

/-- Uniform relative AEP: `f t θ / t → -h θ` uniformly in `θ`
(Shalizi's Assumption 3 together with Assumption 5 for the trivial sieve `G_t = Θ`). -/
def UniformAEP (f : ℕ → Θ → ℝ) (h : Θ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t : ℕ in atTop, ∀ θ, |f t θ / t + h θ| ≤ ε

/-- Integrated likelihood (evidence) at time `t`. -/
noncomputable def evidence (μ : Measure Θ) (f : ℕ → Θ → ℝ) (t : ℕ) : ℝ :=
  ∫ θ, exp (f t θ) ∂μ

/-- Posterior probability of `A` at time `t`. -/
noncomputable def post (μ : Measure Θ) (f : ℕ → Θ → ℝ) (t : ℕ) (A : Set Θ) : ℝ :=
  (∫ θ in A, exp (f t θ) ∂μ) / evidence μ f t

variable {μ : Measure Θ} {f : ℕ → Θ → ℝ} {h : Θ → ℝ}

set_option linter.unusedSectionVars false

lemma UniformAEP.upper (hU : UniformAEP f h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ θ, f t θ ≤ t * (-h θ + ε) := by
  filter_upwards [hU ε hε, eventually_ge_atTop 1] with t ht ht1 θ
  have tpos : (0:ℝ) < t := by exact_mod_cast ht1
  have h1 : f t θ / t ≤ -h θ + ε := by linarith [(abs_le.1 (ht θ)).2]
  rw [div_le_iff₀ tpos] at h1
  linarith

lemma UniformAEP.lower (hU : UniformAEP f h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ θ, t * (-h θ - ε) ≤ f t θ := by
  filter_upwards [hU ε hε, eventually_ge_atTop 1] with t ht ht1 θ
  have tpos : (0:ℝ) < t := by exact_mod_cast ht1
  have h1 : -h θ - ε ≤ f t θ / t := by linarith [(abs_le.1 (ht θ)).1]
  rw [le_div_iff₀ tpos] at h1
  linarith

lemma integrable_exp_of_ae_le [IsFiniteMeasure μ] {g : Θ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ᵐ θ ∂μ, g θ ≤ C) : Integrable (fun θ => exp (g θ)) μ := by
  refine Integrable.mono' (integrable_const (exp C))
    (Real.measurable_exp.comp hg).aestronglyMeasurable ?_
  filter_upwards [hC] with θ hθ
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 hθ

/-- Upper bound on the evidence (only needs `h ≥ c` a.e.). -/
lemma evidence_upper [IsFiniteMeasure μ] (hf : ∀ t, Measurable (f t)) (hU : UniformAEP f h)
    {c : ℝ} (hc : ∀ᵐ θ ∂μ, c ≤ h θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, Integrable (fun θ => exp (f t θ)) μ ∧
      evidence μ f t ≤ μ.real univ * exp (t * (-c + ε)) := by
  filter_upwards [hU.upper hε] with t ht
  have tpos : (0:ℝ) ≤ t := by positivity
  have hb : ∀ᵐ θ ∂μ, f t θ ≤ t * (-c + ε) := by
    filter_upwards [hc] with θ hθ
    calc f t θ ≤ t * (-h θ + ε) := ht θ
      _ ≤ t * (-c + ε) := by apply mul_le_mul_of_nonneg_left _ tpos; linarith
  have hi := integrable_exp_of_ae_le (hf t) hb
  refine ⟨hi, ?_⟩
  calc evidence μ f t ≤ ∫ _θ, exp (t * (-c + ε)) ∂μ := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards [hb] with θ hθ
        exact exp_le_exp.2 hθ
    _ = μ.real univ * exp (t * (-c + ε)) := by rw [integral_const, smul_eq_mul]

/-- Lower bound on the evidence from the prior mass of a near-optimal level set
(Shalizi's Lemma 3). -/
lemma evidence_lower [IsFiniteMeasure μ] (hf : ∀ t, Measurable (f t)) (hh : Measurable h)
    (hU : UniformAEP f h) {c : ℝ} (hc : ∀ᵐ θ ∂μ, c ≤ h θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop,
      μ.real {θ | h θ < c + ε} * exp (t * (-c - 2 * ε)) ≤ evidence μ f t := by
  filter_upwards [evidence_upper hf hU hc hε, hU.lower hε] with t hup hl
  obtain ⟨hi, -⟩ := hup
  have tpos : (0:ℝ) ≤ t := by positivity
  have hS : MeasurableSet {θ | h θ < c + ε} := measurableSet_lt hh measurable_const
  calc μ.real {θ | h θ < c + ε} * exp (t * (-c - 2 * ε))
      = exp (t * (-c - 2 * ε)) * μ.real {θ | h θ < c + ε} := mul_comm _ _
    _ ≤ ∫ θ in {θ | h θ < c + ε}, exp (f t θ) ∂μ := by
        apply setIntegral_ge_of_const_le_real hS (measure_ne_top _ _) _ hi.integrableOn
        intro θ hθ
        apply exp_le_exp.2
        have hθ' : h θ < c + ε := hθ
        calc t * (-c - 2 * ε) ≤ t * (-h θ - ε) := by
              apply mul_le_mul_of_nonneg_left _ tpos; linarith
          _ ≤ f t θ := hl θ
    _ ≤ evidence μ f t :=
        setIntegral_le_integral hi (Eventually.of_forall fun θ => (exp_pos _).le)

lemma measureReal_pos_of_pos [IsFiniteMeasure μ] {s : Set Θ} (hs : 0 < μ s) : 0 < μ.real s := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)

lemma IsEssInf.real_pos [IsFiniteMeasure μ] {c : ℝ} (hE : IsEssInf μ h c) {ε : ℝ} (hε : 0 < ε) :
    0 < μ.real {θ | h θ < c + ε} :=
  measureReal_pos_of_pos (hE.pos ε hε)

lemma IsEssInf.real_univ_pos [IsFiniteMeasure μ] {c : ℝ} (hE : IsEssInf μ h c) :
    0 < μ.real univ :=
  measureReal_pos_of_pos (lt_of_lt_of_le (hE.pos 1 one_pos) (measure_mono (subset_univ _)))

/-- The evidence is eventually positive. -/
lemma evidence_pos [IsFiniteMeasure μ] (hf : ∀ t, Measurable (f t)) (hh : Measurable h)
    (hU : UniformAEP f h) {c : ℝ} (hE : IsEssInf μ h c) :
    ∀ᶠ t : ℕ in atTop, 0 < evidence μ f t := by
  filter_upwards [evidence_lower hf hh hU hE.ae_le one_pos] with t ht
  exact lt_of_lt_of_le (mul_pos (hE.real_pos one_pos) (exp_pos _)) ht

/-- **Exponential rate of the evidence.**  `(1/t) log ∫ e^{f_t} dμ → -h*`, where `h*` is the
essential infimum of the divergence rate `h` under the prior. -/
theorem tendsto_log_evidence [IsFiniteMeasure μ] (hf : ∀ t, Measurable (f t))
    (hh : Measurable h) (hU : UniformAEP f h) {c : ℝ} (hE : IsEssInf μ h c) :
    Tendsto (fun t : ℕ => log (evidence μ f t) / t) atTop (𝓝 (-c)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    set ε := (-c - a) / 4 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    have ha' : a = -c - 4 * ε := by rw [hεdef]; ring
    set m := μ.real {θ | h θ < c + ε}
    have hm : 0 < m := hE.real_pos hε
    have hlim : Tendsto (fun t : ℕ => log m / t) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [evidence_lower hf hh hU hE.ae_le hε, eventually_ge_atTop 1,
      hlim.eventually (lt_mem_nhds (show (-ε : ℝ) < 0 by linarith))] with t hl ht1 hlog
    have tpos : (0:ℝ) < t := by exact_mod_cast ht1
    have hpos : 0 < m * exp (t * (-c - 2 * ε)) := mul_pos hm (exp_pos _)
    have hZ : log m + t * (-c - 2 * ε) ≤ log (evidence μ f t) := by
      have := log_le_log hpos hl
      rwa [log_mul hm.ne' (exp_pos _).ne', log_exp] at this
    have hlog' : -ε * t < log m := by rwa [lt_div_iff₀ tpos] at hlog
    rw [lt_div_iff₀ tpos, ha']
    nlinarith [mul_pos tpos hε]
  · intro b hb
    set ε := (b + c) / 4 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    have hb' : b = -c + 4 * ε := by rw [hεdef]; ring
    set M := μ.real univ
    have hM : 0 < M := hE.real_univ_pos
    have hlim : Tendsto (fun t : ℕ => log M / t) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [evidence_upper hf hU hE.ae_le hε, evidence_pos hf hh hU hE,
      eventually_ge_atTop 1,
      hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε by linarith))] with t hup hZpos ht1 hlog
    obtain ⟨-, hu⟩ := hup
    have tpos : (0:ℝ) < t := by exact_mod_cast ht1
    have hZ : log (evidence μ f t) ≤ log M + t * (-c + ε) := by
      have := log_le_log hZpos hu
      rwa [log_mul hM.ne' (exp_pos _).ne', log_exp] at this
    have hlog' : log M < ε * t := by rwa [div_lt_iff₀ tpos] at hlog
    rw [div_lt_iff₀ tpos, hb']
    nlinarith [mul_pos tpos hε]

lemma tendsto_const_mul_exp_neg (K δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t : ℕ => K * exp (t * (-δ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℕ => (t : ℝ) * (-δ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith)
  simpa using (tendsto_exp_atBot.comp h1).const_mul K

/-- **Shalizi's Theorem 3** (uniform-sieve version).  A set whose essential divergence rate
exceeds the optimum `h*` loses all posterior mass, exponentially fast. -/
theorem post_tendsto_zero [IsFiniteMeasure μ] (hf : ∀ t, Measurable (f t)) (hh : Measurable h)
    (hU : UniformAEP f h) {c : ℝ} (hE : IsEssInf μ h c) {A : Set Θ} {c' : ℝ} (hcc : c < c')
    (hA : ∀ᵐ θ ∂μ.restrict A, c' ≤ h θ) :
    Tendsto (fun t => post μ f t A) atTop (𝓝 0) := by
  set ε := (c' - c) / 6 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set m := μ.real {θ | h θ < c + ε}
  have hm : 0 < m := hE.real_pos hε
  set K := (μ.restrict A).real univ
  have hlim := tendsto_const_mul_exp_neg (K / m) (3 * ε) (by linarith)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [evidence_pos hf hh hU hE] with t hZ
    exact div_nonneg (integral_nonneg fun θ => (exp_pos _).le) hZ.le
  · filter_upwards [evidence_upper (μ := μ.restrict A) hf hU hA hε,
      evidence_lower hf hh hU hE.ae_le hε, evidence_pos hf hh hU hE] with t hup hl hZ
    obtain ⟨-, hu⟩ := hup
    have hK : 0 ≤ K := measureReal_nonneg
    unfold post
    rw [div_le_iff₀ hZ]
    have key : K / m * exp (t * (-(3 * ε))) * (m * exp (t * (-c - 2 * ε)))
        = K * exp (t * (-c' + ε)) := by
      have hc' : c' = c + 6 * ε := by rw [hεdef]; ring
      rw [hc', show K / m * exp (t * (-(3 * ε))) * (m * exp (t * (-c - 2 * ε)))
          = K * (m / m) * (exp (t * (-(3 * ε))) * exp (t * (-c - 2 * ε))) by ring,
        div_self hm.ne', mul_one, ← exp_add]
      congr 1
      congr 1
      ring
    calc (∫ θ in A, exp (f t θ) ∂μ) ≤ K * exp (t * (-c' + ε)) := hu
      _ = K / m * exp (t * (-(3 * ε))) * (m * exp (t * (-c - 2 * ε))) := key.symm
      _ ≤ K / m * exp (t * (-(3 * ε))) * evidence μ f t := by
          apply mul_le_mul_of_nonneg_left hl
          exact mul_nonneg (div_nonneg hK hm.le) (exp_pos _).le

/-- **Shalizi's Theorem 4** (uniform-sieve version): the posterior mass of `A` decays at the
exact exponential rate `J(A) = h(A) - h*`. -/
theorem tendsto_log_post [IsFiniteMeasure μ] (hf : ∀ t, Measurable (f t)) (hh : Measurable h)
    (hU : UniformAEP f h) {c : ℝ} (hE : IsEssInf μ h c) {A : Set Θ} {cA : ℝ}
    (hEA : IsEssInf (μ.restrict A) h cA) :
    Tendsto (fun t : ℕ => log (post μ f t A) / t) atTop (𝓝 (-(cA - c))) := by
  have h1 := tendsto_log_evidence (μ := μ.restrict A) hf hh hU hEA
  have h2 := tendsto_log_evidence hf hh hU hE
  have h3 := h1.sub h2
  rw [show -(cA - c) = -cA - -c by ring]
  refine h3.congr' ?_
  filter_upwards [evidence_pos (μ := μ.restrict A) hf hh hU hEA,
    evidence_pos hf hh hU hE] with t hA hZ
  change log (evidence (μ.restrict A) f t) / t - log (evidence μ f t) / t
    = log (evidence (μ.restrict A) f t / evidence μ f t) / t
  rw [log_div hA.ne' hZ.ne', sub_div]

/-- **Posterior concentration** on the divergence-minimizing set. -/
theorem post_concentrates [IsFiniteMeasure μ] (hf : ∀ t, Measurable (f t)) (hh : Measurable h)
    (hU : UniformAEP f h) {c : ℝ} (hE : IsEssInf μ h c) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => post μ f t {θ | h θ < c + δ}) atTop (𝓝 1) := by
  set S := {θ | h θ < c + δ}
  have hS : MeasurableSet S := measurableSet_lt hh measurable_const
  have hc : ∀ᵐ θ ∂μ.restrict Sᶜ, c + δ ≤ h θ := by
    apply ae_restrict_of_forall_mem hS.compl
    intro θ hθ
    simpa [S] using hθ
  have h0 := post_tendsto_zero hf hh hU hE (by linarith : c < c + δ) hc
  have h1 : Tendsto (fun t => 1 - post μ f t Sᶜ) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h0
  refine h1.congr' ?_
  filter_upwards [evidence_upper hf hU hE.ae_le one_pos, evidence_pos hf hh hU hE]
    with t hup hZ
  obtain ⟨hi, -⟩ := hup
  unfold post
  have hsplit : (∫ θ in S, exp (f t θ) ∂μ) + (∫ θ in Sᶜ, exp (f t θ) ∂μ) = evidence μ f t :=
    integral_add_compl hS hi
  rw [eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne', one_mul]
  linarith

end ShaliziPhylo
