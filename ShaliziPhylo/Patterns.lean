/-
Finite site-pattern models (the phylogenetic likelihood of Zhang & Matsen, eq. (2)).

* `loglik_eq_mul_sum_empFreq` : the site-independent log-likelihood depends on the data only
  through the empirical pattern frequencies (pattern sufficiency).
* `abs_loglik_div_sub_le`     : uniform-in-`θ` deviation bound
  `|ℓ_t(θ)/t - G(θ; p)| ≤ L ‖p̂_t - p‖₁` when `|log P θ x| ≤ L`.
* `uniformAEP_of_empFreq`     : if the empirical pattern frequencies converge to *any* `p*`
  (whatever the dependence between sites, whatever the true process), then Shalizi's uniform
  relative AEP holds with divergence rate `h θ = -G(θ; p*)`.
-/
import ShaliziPhylo.Integrated

open MeasureTheory Filter Topology Real Set Finset

namespace ShaliziPhylo

variable {α : Type*} [Fintype α] [DecidableEq α] {Θ : Type*}

/-- Number of the first `t` sites showing pattern `x`. -/
def patCount (Y : ℕ → α) (t : ℕ) (x : α) : ℕ := ((range t).filter (fun i => Y i = x)).card

/-- Empirical pattern frequencies of the first `t` sites. -/
noncomputable def empFreq (Y : ℕ → α) (t : ℕ) (x : α) : ℝ := (patCount Y t x : ℝ) / t

/-- Site-independent (working-model) log-likelihood of the first `t` sites. -/
noncomputable def loglik (P : Θ → α → ℝ) (Y : ℕ → α) (t : ℕ) (θ : Θ) : ℝ :=
  ∑ i ∈ range t, log (P θ (Y i))

/-- Expected per-site log-likelihood under a pattern law `p`. -/
noncomputable def siteLL (P : Θ → α → ℝ) (p : α → ℝ) (θ : Θ) : ℝ :=
  ∑ x, p x * log (P θ x)

lemma loglik_eq_sum_count (P : Θ → α → ℝ) (Y : ℕ → α) (t : ℕ) (θ : Θ) :
    loglik P Y t θ = ∑ x, (patCount Y t x : ℝ) * log (P θ x) := by
  unfold loglik patCount
  rw [← Finset.sum_fiberwise (range t) Y (fun i => log (P θ (Y i)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => log (P θ x))
    (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const, nsmul_eq_mul]

/-- **Pattern sufficiency.** -/
theorem loglik_eq_mul_sum_empFreq (P : Θ → α → ℝ) (Y : ℕ → α) (t : ℕ) (θ : Θ) :
    loglik P Y t θ = t * ∑ x, empFreq Y t x * log (P θ x) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [loglik]
  · have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [loglik_eq_sum_count, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold empFreq
    field_simp

/-- Uniform deviation bound between the per-site log-likelihood and its limit. -/
theorem abs_loglik_div_sub_le (P : Θ → α → ℝ) (Y : ℕ → α) (p : α → ℝ) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L) {t : ℕ} (ht : 0 < t) (θ : Θ) :
    |loglik P Y t θ / t - siteLL P p θ| ≤ L * ∑ x, |empFreq Y t x - p x| := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [loglik_eq_mul_sum_empFreq, mul_div_cancel_left₀ _ ht', siteLL, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hL θ x) (abs_nonneg _)

/-- **Shalizi's uniform AEP for phylogenetic models.**  Convergence of the empirical pattern
frequencies to `p*` (for any dependence structure, any true process) gives the uniform relative
AEP with divergence rate `-siteLL P p*`. -/
theorem uniformAEP_of_empFreq (P : Θ → α → ℝ) (Y : ℕ → α) (p : α → ℝ) {L : ℝ}
    (hL : ∀ θ x, |log (P θ x)| ≤ L)
    (hY : ∀ x, Tendsto (fun t => empFreq Y t x) atTop (𝓝 (p x))) :
    UniformAEP (loglik P Y) (fun θ => -siteLL P p θ) := by
  intro ε hε
  have hS : Tendsto (fun t => L * ∑ x, |empFreq Y t x - p x|) atTop (𝓝 0) := by
    have h1 : ∀ x ∈ (univ : Finset α),
        Tendsto (fun t => |empFreq Y t x - p x|) atTop (𝓝 0) := fun x _ => by
      simpa using ((hY x).sub_const (p x)).abs
    have := tendsto_finsetSum _ h1
    simp only [Finset.sum_const_zero] at this
    simpa using this.const_mul L
  filter_upwards [hS.eventually (ge_mem_nhds hε), eventually_ge_atTop 1] with t hSt ht θ
  have := abs_loglik_div_sub_le P Y p hL ht θ
  rw [← sub_eq_add_neg]
  linarith

end ShaliziPhylo
