/-
**The leading term of the likelihood is a parsimony score.**

Štefankovič and Vigoda's Lemma 2.1 expands the likelihood of a tree as the branch-length scale
`ε → 0` and reads off the leading term, which is a weighted parsimony score; the abstract calls
this "the leading term of the maximum likelihood function of a tree `T` is the maximum parsimony
score", and attributes the observation to Felsenstein.  The expansion itself is model-specific, and
is not formalized here.

What makes it *work* is not model-specific at all.  The likelihood is a positive combination of
powers of `ε`, one power per assignment of states to internal nodes, and the exponent counts
substitutions.  Any such combination is pinned between two multiples of its **smallest** exponent,
so for small `ε` the comparison between two trees is decided by the smallest exponent alone -- that
is, by the parsimony score.  That mechanism is what is formalized here, in the only generality it
has:

* `sum_pow_le_total_mul`  : `∑ cᵢ ε^{kᵢ} ≤ (∑ cᵢ) · ε^m` when every `kᵢ ≥ m` and `ε ≤ 1`.
* `mul_pow_le_sum_pow`    : `(∑_{kᵢ = m} cᵢ) · ε^m ≤ ∑ cᵢ ε^{kᵢ}`, keeping the minimal terms.
* `sum_pow_lt_of_exponent_lt` : if one sum's minimal exponent is strictly smaller, it is strictly
  larger for every small enough `ε`, with an explicit threshold.

The last of these is the inference the expansion is for: **the smaller parsimony score wins the
likelihood comparison once the branch lengths are short enough**, and the threshold is explicit
rather than asymptotic.  What is still missing between this and Lemma 2.1 is the identification of
the exponents with substitution counts on a tree, which is where the model enters.

Tuffley and Steel (1997) are the exact statement in the other direction: under no common mechanism,
parsimony and likelihood agree for *all* branch lengths, not only short ones.
-/
import Mathlib

namespace ShaliziPhylo.Parsimony

open Finset

/-- **The total mass at the minimal exponent is an upper bound.**  Every term of a positive
combination of powers is at most its coefficient times the smallest power, once `ε ≤ 1`. -/
theorem sum_pow_le_total_mul {I : Type*} [Fintype I] (c : I → ℝ) (k : I → ℕ) (m : ℕ)
    (hm : ∀ i, m ≤ k i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, c i * ε ^ k i ≤ (∑ i, c i) * ε ^ m := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1 (hm i)) (hc i)

/-- **The minimal-exponent terms are a lower bound.**  Discarding every term whose exponent exceeds
`m` can only lower the sum, and what is left is exactly `(∑_{kᵢ = m} cᵢ) · ε^m`. -/
theorem mul_pow_le_sum_pow {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ) (k : I → ℕ)
    (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hc : ∀ i, 0 ≤ c i) :
    (∑ i ∈ Finset.univ.filter (fun i => k i = m), c i) * ε ^ m ≤ ∑ i, c i * ε ^ k i := by
  rw [Finset.sum_mul]
  have heq : ∑ i ∈ Finset.univ.filter (fun i => k i = m), c i * ε ^ m
      = ∑ i ∈ Finset.univ.filter (fun i => k i = m), c i * ε ^ k i :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => mul_nonneg (hc i) (pow_nonneg hε0 _))

/-- **The smaller exponent wins, below an explicit threshold.**

The first sum has all exponents at least `m₁` and positive mass `A` exactly at `m₁`; the second has
all exponents at least `m₂ > m₁` and total mass `D`.  Then the first strictly exceeds the second
for every `ε` below `min 1 (A / D)`.

Read with the exponents as parsimony scores: once the branch lengths are short enough, the tree with
the smaller score has the larger likelihood, and "short enough" is `A / D`, a ratio of the mass at
the optimum to the total mass of the competitor.  No asymptotics are involved. -/
theorem sum_pow_lt_of_exponent_lt {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {c : I → ℝ} {d : J → ℝ} {k : I → ℕ} {l : J → ℕ} {m₁ m₂ : ℕ}
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, 0 ≤ d j)
    (hk : ∀ i, m₁ ≤ k i) (hl : ∀ j, m₂ ≤ l j) (hlt : m₁ < m₂)
    (hD : 0 < ∑ j, d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmall : ε < (∑ i ∈ Finset.univ.filter (fun i => k i = m₁), c i) / (∑ j, d j)) :
    ∑ j, d j * ε ^ l j < ∑ i, c i * ε ^ k i := by
  set A := ∑ i ∈ Finset.univ.filter (fun i => k i = m₁), c i with hAdef
  have hεp : (0:ℝ) < ε ^ m₁ := pow_pos hε0 m₁
  -- one factor of `ε` is spent on the exponent gap
  have hstep : ε ^ m₂ ≤ ε ^ m₁ * ε := by
    calc ε ^ m₂ ≤ ε ^ (m₁ + 1) :=
          pow_le_pow_of_le_one (le_of_lt hε0) (le_of_lt hε1) hlt
      _ = ε ^ m₁ * ε := pow_succ ε m₁
  have hupper : ∑ j, d j * ε ^ l j ≤ (∑ j, d j) * ε ^ m₂ :=
    sum_pow_le_total_mul d l m₂ hl (le_of_lt hε0) (le_of_lt hε1) hd
  have hlower : A * ε ^ m₁ ≤ ∑ i, c i * ε ^ k i :=
    mul_pow_le_sum_pow c k m₁ (le_of_lt hε0) hc
  -- the threshold, cleared of its denominator
  have hDA : (∑ j, d j) * ε < A := by
    rw [lt_div_iff₀ hD] at hsmall; linarith [hsmall]
  have hchain : (∑ j, d j) * ε ^ m₂ < A * ε ^ m₁ := by
    calc (∑ j, d j) * ε ^ m₂ ≤ (∑ j, d j) * (ε ^ m₁ * ε) :=
          mul_le_mul_of_nonneg_left hstep (le_of_lt hD)
      _ = ((∑ j, d j) * ε) * ε ^ m₁ := by ring
      _ < A * ε ^ m₁ := by exact mul_lt_mul_of_pos_right hDA hεp
  linarith

end ShaliziPhylo.Parsimony
