/-
**How much does integrating over the alignment and the model matter?**

`w τ a` is the joint weight `π(τ, a) · p(S | τ, a)`, where `τ` is a topology and `a` ranges over
(alignment, model) pairs.  Two posteriors on topologies:

* `integratedPost w τ ∝ ∑ a, w τ a`   — integrate over alignment and model;
* `plugPost w a₀ τ ∝ w τ a₀`          — condition on one alignment `Â` and one model `M̂`.

Write `condNuis w a₀ τ = w τ a₀ / ∑ a, w τ a` for `p(Â, M̂ | S, τ)`.

Topology:
* `plugPost_eq_tilt`      : the plug-in posterior is the integrated posterior *tilted* by `condNuis`.
* `logOdds_shift`         : EXACT.  Plug-in log-odds = integrated log-odds + the log-ratio of
                            `condNuis`.  Fixing the alignment and model shifts topology log-odds by
                            exactly how much better the chosen pair is explained by one topology
                            than by the other.
* `tvDist_tilt_le`        : if `condNuis` lies in `[a, b]` the two posteriors are within
                            `(√b - √a)/(√b + √a)` in total variation; `tvDist_tilt_le_tanh` writes
                            this as `tanh (Ω/4)` when `b / a = exp Ω`.  Sharp.
* `abs_sum_sub_le_tvDist` : hence *every* clade probability moves by at most that much.

Branch lengths (the integrated posterior is a finite mixture over `(alignment, model)`):
* `mixVar_eq`             : law of total variance, `Var_int = E[within] + Var[between]`.
* `within_le_mixVar`      : the plug-in reports only the within-component part, so it understates
                            the uncertainty by exactly the between-component variance.
* `abs_mixMean_sub_le`    : the mean shift is at most `(1 - v a₀) · D`, with `D` the spread of the
                            component means.  Note it does not shrink as sites are added.
-/
import Mathlib

open Finset Real

namespace ShaliziPhylo

/-! ### Total variation distance for finite mass functions -/

section TV

variable {T : Type*} [Fintype T]

/-- Total variation distance between two finitely supported mass functions. -/
noncomputable def tvDist (p q : T → ℝ) : ℝ := (∑ τ, |p τ - q τ|) / 2

lemma tvDist_nonneg (p q : T → ℝ) : 0 ≤ tvDist p q := by
  unfold tvDist; positivity

lemma tvDist_comm (p q : T → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  exact congrArg (· / 2) (Finset.sum_congr rfl fun τ _ => abs_sub_comm _ _)

lemma abs_eq_posPart_add (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith : (-x) ≤ 0), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (by linarith : (0:ℝ) ≤ -x), zero_add]

lemma self_eq_posPart_sub (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith : (-x) ≤ 0), sub_zero]
  · rw [max_eq_right hx, max_eq_left (by linarith : (0:ℝ) ≤ -x), zero_sub, neg_neg]

/-- For mass functions of equal total mass, the positive part carries exactly the TV distance. -/
lemma sum_posPart_eq_tvDist {p q : T → ℝ} (h : ∑ τ, p τ = ∑ τ, q τ) :
    ∑ τ, max (p τ - q τ) 0 = tvDist p q := by
  have h0 : ∑ τ, (p τ - q τ) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have e1 : ∑ τ, |p τ - q τ|
      = (∑ τ, max (p τ - q τ) 0) + ∑ τ, max (-(p τ - q τ)) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => abs_eq_posPart_add _
  have e2 : (∑ τ, max (p τ - q τ) 0) - ∑ τ, max (-(p τ - q τ)) 0 = 0 := by
    rw [← Finset.sum_sub_distrib,
      show (∑ τ, (max (p τ - q τ) 0 - max (-(p τ - q τ)) 0)) = ∑ τ, (p τ - q τ) from
        Finset.sum_congr rfl fun τ _ => (self_eq_posPart_sub _).symm]
    exact h0
  unfold tvDist
  linarith

/-- **Every event's probability moves by at most the TV distance.**  Applied below with `A` the set
of topologies containing a given clade. -/
theorem abs_sum_sub_le_tvDist {p q : T → ℝ} (h : ∑ τ, p τ = ∑ τ, q τ) (A : Finset T) :
    |(∑ τ ∈ A, p τ) - ∑ τ ∈ A, q τ| ≤ tvDist p q := by
  have step : ∀ (f g : T → ℝ), ∑ τ, f τ = ∑ τ, g τ →
      (∑ τ ∈ A, f τ) - (∑ τ ∈ A, g τ) ≤ tvDist f g := by
    intro f g hfg
    rw [← Finset.sum_sub_distrib]
    calc ∑ τ ∈ A, (f τ - g τ) ≤ ∑ τ ∈ A, max (f τ - g τ) 0 :=
          Finset.sum_le_sum fun τ _ => le_max_left _ _
      _ ≤ ∑ τ, max (f τ - g τ) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun i _ _ => le_max_right _ _)
      _ = tvDist f g := sum_posPart_eq_tvDist hfg
  rw [abs_sub_le_iff]
  exact ⟨step p q h, by rw [tvDist_comm]; exact step q p h.symm⟩

end TV

/-! ### Tilting a distribution by a bounded weight -/

section Tilt

variable {T : Type*} [Fintype T]

/-- `tilt p r`: the distribution `p` reweighted by `r` and renormalized. -/
noncomputable def tilt (p r : T → ℝ) : T → ℝ := fun τ => p τ * r τ / ∑ σ, p σ * r σ

/-- A convex function lies below its chord: `(r - Z)⁺ · (b - a) ≤ (b - Z)(r - a)`. -/
lemma posPart_sub_mul_le {a b r Z : ℝ} (hr : a ≤ r) (hr' : r ≤ b) (hZ : a ≤ Z) (hZ' : Z ≤ b) :
    max (r - Z) 0 * (b - a) ≤ (b - Z) * (r - a) := by
  rcases le_total r Z with h | h
  · rw [max_eq_right (by linarith)]
    have : 0 ≤ (b - Z) * (r - a) := mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hZ') (sub_nonneg.2 h)]

lemma sum_tilt_mem_Icc {p r : T → ℝ} (hp : ∀ τ, 0 ≤ p τ) (hp1 : ∑ τ, p τ = 1)
    {a b : ℝ} (hab : ∀ τ, a ≤ r τ ∧ r τ ≤ b) :
    a ≤ ∑ σ, p σ * r σ ∧ ∑ σ, p σ * r σ ≤ b := by
  constructor
  · calc a = ∑ σ, p σ * a := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ ∑ σ, p σ * r σ :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hab σ).1 (hp σ)
  · calc ∑ σ, p σ * r σ ≤ ∑ σ, p σ * b :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hab σ).2 (hp σ)
      _ = b := by rw [← Finset.sum_mul, hp1, one_mul]

/-- **Tilting bound.**  If the tilt weight varies only within `[a, b]` with `0 < a`, the tilted and
untilted distributions are within `(√b - √a)/(√b + √a)` in total variation.  This is sharp: the
two-point weight distribution attains it. -/
theorem tvDist_tilt_le {p r : T → ℝ} (hp : ∀ τ, 0 ≤ p τ) (hp1 : ∑ τ, p τ = 1)
    {a b : ℝ} (ha : 0 < a) (hab : ∀ τ, a ≤ r τ ∧ r τ ≤ b) :
    tvDist p (tilt p r) ≤ (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := by
  have hne : Nonempty T := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    simp at hp1
  obtain ⟨τ₀⟩ := hne
  have hab' : a ≤ b := (hab τ₀).1.trans (hab τ₀).2
  have hb : 0 < b := lt_of_lt_of_le ha hab'
  set Z := ∑ σ, p σ * r σ with hZdef
  obtain ⟨hZa, hZb⟩ := sum_tilt_mem_Icc hp hp1 hab
  have hZ : 0 < Z := lt_of_lt_of_le ha hZa
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  -- TV equals `(1/Z) * ∑ p · (r - Z)⁺`
  set S := ∑ τ, p τ * max (r τ - Z) 0 with hSdef
  have hTV : tvDist p (tilt p r) = S / Z := by
    have hterm : ∀ τ, |p τ - tilt p r τ| = p τ * |Z - r τ| / Z := by
      intro τ
      unfold tilt
      rw [← hZdef, show p τ - p τ * r τ / Z = p τ * (Z - r τ) / Z by field_simp,
        abs_div, abs_of_pos hZ, abs_mul, abs_of_nonneg (hp τ)]
    have habs : ∀ τ, |Z - r τ| = (Z - r τ) + 2 * max (r τ - Z) 0 := by
      intro τ
      rw [abs_eq_posPart_add (Z - r τ), show -(Z - r τ) = r τ - Z by ring]
      rcases le_total (r τ) Z with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hzero : ∑ τ, p τ * (Z - r τ) = 0 := by
      have : ∀ τ, p τ * (Z - r τ) = p τ * Z - p τ * r τ := fun τ => by ring
      rw [Finset.sum_congr rfl fun τ _ => this τ, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hp1, one_mul, ← hZdef, sub_self]
    unfold tvDist
    rw [Finset.sum_congr rfl fun τ _ => hterm τ, ← Finset.sum_div]
    rw [show ∑ τ, p τ * |Z - r τ|
        = (∑ τ, p τ * (Z - r τ)) + 2 * ∑ τ, p τ * max (r τ - Z) 0 from by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun τ _ => by rw [habs τ]; ring]
    rw [hzero, zero_add, ← hSdef]
    field_simp
  -- chord bound: `(b - a) * S ≤ (b - Z)(Z - a)`
  have hchord : (b - a) * S ≤ (b - Z) * (Z - a) := by
    have hpt : ∀ τ, p τ * max (r τ - Z) 0 * (b - a) ≤ (b - Z) * (p τ * (r τ - a)) := by
      intro τ
      have h := mul_le_mul_of_nonneg_left
        (posPart_sub_mul_le (hab τ).1 (hab τ).2 hZa hZb) (hp τ)
      calc p τ * max (r τ - Z) 0 * (b - a) = p τ * (max (r τ - Z) 0 * (b - a)) := by ring
        _ ≤ p τ * ((b - Z) * (r τ - a)) := h
        _ = (b - Z) * (p τ * (r τ - a)) := by ring
    have hsum : S * (b - a) ≤ (b - Z) * ∑ τ, p τ * (r τ - a) := by
      rw [hSdef, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun τ _ => hpt τ
    have hra : ∑ τ, p τ * (r τ - a) = Z - a := by
      have : ∀ τ, p τ * (r τ - a) = p τ * r τ - p τ * a := fun τ => by ring
      rw [Finset.sum_congr rfl fun τ _ => this τ, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hp1, one_mul, ← hZdef]
    rw [hra] at hsum
    linarith
  -- AM–GM: `(b - Z)(Z - a) ≤ Z (√b - √a)²`
  have hab2 : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by rw [mul_pow, hsqa, hsqb]
  have hamgm : (b - Z) * (Z - a) ≤ Z * (Real.sqrt b - Real.sqrt a) ^ 2 := by
    nlinarith [sq_nonneg (Z - Real.sqrt a * Real.sqrt b), hab2, hsqa, hsqb]
  -- combine, factoring `b - a = (√b - √a)(√b + √a)`
  have hfac : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
    nlinarith [hsqa, hsqb]
  have hSnn : 0 ≤ S :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hp τ) (le_max_right _ _)
  rw [hTV, div_le_div_iff₀ hZ (by positivity)]
  rcases eq_or_lt_of_le (Real.sqrt_le_sqrt hab' : Real.sqrt a ≤ Real.sqrt b) with heq | hlt
  · -- degenerate case `a = b`: the weight is constant, so `S = 0`
    have hba : a = b := by nlinarith [hsqa, hsqb, heq]
    have hZa' : Z = a := le_antisymm (by linarith [hZb]) hZa
    have hS0 : S = 0 := by
      rw [hSdef]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have hrZ : r τ ≤ Z := by rw [hZa', hba]; exact (hab τ).2
      rw [max_eq_right (by linarith), mul_zero]
    rw [hS0, ← heq]
    simp
  · have hpos : 0 < Real.sqrt b - Real.sqrt a := by linarith
    have key : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) * S
        ≤ Z * ((Real.sqrt b - Real.sqrt a) * (Real.sqrt b - Real.sqrt a)) := by
      rw [← hfac]
      nlinarith [hchord, hamgm]
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [key]

/-- The bound in `tanh` form: if the tilt weight spans a factor `exp Ω`, the two posteriors are
within `tanh (Ω/4)` in total variation. -/
theorem tvDist_tilt_le_tanh {p r : T → ℝ} (hp : ∀ τ, 0 ≤ p τ) (hp1 : ∑ τ, p τ = 1)
    {a Ω : ℝ} (ha : 0 < a) (hΩ : 0 ≤ Ω)
    (hab : ∀ τ, a ≤ r τ ∧ r τ ≤ a * Real.exp Ω) :
    tvDist p (tilt p r) ≤ Real.tanh (Ω / 4) := by
  have h := tvDist_tilt_le hp hp1 ha hab
  refine h.trans (le_of_eq ?_)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have he : Real.sqrt (Real.exp Ω) = Real.exp (Ω / 2) := by
    rw [show Real.exp Ω = Real.exp (Ω / 2) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
      Real.sqrt_sq (Real.exp_pos _).le]
  have hmul : Real.sqrt (a * Real.exp Ω) = Real.sqrt a * Real.exp (Ω / 2) := by
    rw [Real.sqrt_mul ha.le, he]
  have hu : 0 < Real.exp (Ω / 4) := Real.exp_pos _
  rw [hmul, show Real.exp (Ω / 2) = Real.exp (Ω / 4) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    show Real.exp (-(Ω / 4)) = 1 / Real.exp (Ω / 4) by rw [Real.exp_neg]; ring]
  field_simp

/-! ### The sharp form: the tilt moves log-odds, not probabilities

`tvDist_tilt_le_tanh` is the worst case over all base distributions, attained only when the event
has baseline probability `1/(1 + exp (Ω/2))`.  For an event away from that point it is far from
tight, and for the alignment-and-model integration it is close to vacuous: real analyses show
log-odds shifts of several nats (Redelings & Suchard 2005, Table 2, report a partition moving from
`PP = 0.553` to `PP = 0.998`, a shift of 2.63 on log₁₀ odds, i.e. `Ω ≥ 6.1`), and `tanh (6.1/4)`
is already `0.91`, which forbids almost nothing.

The sharp statement is that tilting multiplies the *odds* of every event by at most `exp Ω`.  That
stays informative however large `Ω` is, as long as the event is not near even odds, and it is
essentially exact on the published numbers above. -/

/-- **Odds form of the tilting bound, cross-multiplied.**  A tilt whose weight spans a factor
`exp Ω` multiplies the odds of every event by at most `exp Ω`.

Stated without division so that it needs no positivity side conditions on the denominators;
`tilt_le_of_odds` below turns it into an explicit bound on the tilted probability. -/
theorem tilt_odds_le [DecidableEq T] {p r : T → ℝ} (hp : ∀ τ, 0 ≤ p τ) (hp1 : ∑ τ, p τ = 1)
    {a Ω : ℝ} (ha : 0 < a) (hab : ∀ τ, a ≤ r τ ∧ r τ ≤ a * Real.exp Ω) (A : Finset T) :
    (∑ τ ∈ A, p τ * r τ) * (∑ τ ∈ Aᶜ, p τ)
      ≤ Real.exp Ω * ((∑ τ ∈ A, p τ) * (∑ τ ∈ Aᶜ, p τ * r τ)) := by
  have hAc : 0 ≤ ∑ τ ∈ Aᶜ, p τ := Finset.sum_nonneg fun τ _ => hp τ
  have hA : 0 ≤ ∑ τ ∈ A, p τ := Finset.sum_nonneg fun τ _ => hp τ
  -- on `A` the weight is at most `a * exp Ω`; on `Aᶜ` it is at least `a`
  have hup : (∑ τ ∈ A, p τ * r τ) ≤ a * Real.exp Ω * ∑ τ ∈ A, p τ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (hab τ).2 (hp τ) |>.trans_eq (by ring)
  have hlo : a * (∑ τ ∈ Aᶜ, p τ) ≤ ∑ τ ∈ Aᶜ, p τ * r τ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ =>
      (mul_le_mul_of_nonneg_left (hab τ).1 (hp τ)).trans_eq' (by ring)
  calc (∑ τ ∈ A, p τ * r τ) * (∑ τ ∈ Aᶜ, p τ)
      ≤ (a * Real.exp Ω * ∑ τ ∈ A, p τ) * (∑ τ ∈ Aᶜ, p τ) :=
        mul_le_mul_of_nonneg_right hup hAc
    _ = Real.exp Ω * ((∑ τ ∈ A, p τ) * (a * ∑ τ ∈ Aᶜ, p τ)) := by ring
    _ ≤ Real.exp Ω * ((∑ τ ∈ A, p τ) * (∑ τ ∈ Aᶜ, p τ * r τ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hA) (Real.exp_pos _).le

/-- **The odds bound as a bound on the tilted probability.**  If an event has baseline probability
`q` and the tilt weight spans a factor `exp Ω`, the tilted probability is at most
`q e^Ω / (q e^Ω + 1 - q)`.

This is the form to use in practice.  It is sharp, and unlike `tanh (Ω/4)` it stays well below `1`
for an event whose baseline probability is small, which is exactly the regime of a contested clade
under alignment uncertainty. -/
theorem tilt_le_of_odds [DecidableEq T] {p r : T → ℝ} (hp : ∀ τ, 0 ≤ p τ) (hp1 : ∑ τ, p τ = 1)
    {a Ω : ℝ} (ha : 0 < a) (hab : ∀ τ, a ≤ r τ ∧ r τ ≤ a * Real.exp Ω) (A : Finset T)
    (hpos : 0 < ∑ σ, p σ * r σ) :
    (∑ τ ∈ A, tilt p r τ) * ((∑ τ ∈ A, p τ) * Real.exp Ω + (∑ τ ∈ Aᶜ, p τ))
      ≤ Real.exp Ω * (∑ τ ∈ A, p τ) := by
  have hsplit : ∑ τ ∈ Aᶜ, p τ * r τ + ∑ τ ∈ A, p τ * r τ = ∑ σ, p σ * r σ :=
    Finset.sum_compl_add_sum A _
  have htiltA : ∑ τ ∈ A, tilt p r τ = (∑ τ ∈ A, p τ * r τ) / ∑ σ, p σ * r σ := by
    unfold tilt; rw [Finset.sum_div]
  have key := tilt_odds_le hp hp1 ha hab A
  rw [htiltA, div_mul_eq_mul_div, div_le_iff₀ hpos, ← hsplit]
  have hring :
      Real.exp Ω * (∑ τ ∈ A, p τ) * ((∑ τ ∈ Aᶜ, p τ * r τ) + ∑ τ ∈ A, p τ * r τ)
        - (∑ τ ∈ A, p τ * r τ) * ((∑ τ ∈ A, p τ) * Real.exp Ω + ∑ τ ∈ Aᶜ, p τ)
      = Real.exp Ω * ((∑ τ ∈ A, p τ) * (∑ τ ∈ Aᶜ, p τ * r τ))
        - (∑ τ ∈ A, p τ * r τ) * (∑ τ ∈ Aᶜ, p τ) := by ring
  linarith [key, hring]

end Tilt

/-! ### Topology: integrating over the alignment and the model -/

section Topology

variable {T N : Type*} [Fintype T] [Fintype N] [Nonempty T]

/-- Posterior on topologies after integrating over `(alignment, model)`. -/
noncomputable def integratedPost (w : T → N → ℝ) : T → ℝ :=
  fun τ => (∑ a, w τ a) / ∑ σ, ∑ a, w σ a

/-- Posterior on topologies conditional on one `(alignment, model)` pair `a₀`. -/
noncomputable def plugPost (w : T → N → ℝ) (a₀ : N) : T → ℝ :=
  fun τ => w τ a₀ / ∑ σ, w σ a₀

/-- `p(a₀ | S, τ)`: how well topology `τ` explains the chosen alignment and model. -/
noncomputable def condNuis (w : T → N → ℝ) (a₀ : N) : T → ℝ :=
  fun τ => w τ a₀ / ∑ a, w τ a

lemma sum_sum_pos {w : T → N → ℝ} (hrow : ∀ τ, 0 < ∑ a, w τ a) :
    0 < ∑ σ, ∑ a, w σ a :=
  Finset.sum_pos (fun σ _ => hrow σ) Finset.univ_nonempty

lemma integratedPost_mul_condNuis {w : T → N → ℝ} (a₀ : N) (hrow : ∀ τ, 0 < ∑ a, w τ a)
    (τ : T) : integratedPost w τ * condNuis w a₀ τ = w τ a₀ / ∑ σ, ∑ a, w σ a := by
  have h1 : (∑ a, w τ a) ≠ 0 := (hrow τ).ne'
  have h2 : (∑ σ, ∑ a, w σ a) ≠ 0 := (sum_sum_pos hrow).ne'
  unfold integratedPost condNuis
  field_simp

lemma sum_integratedPost_mul_condNuis {w : T → N → ℝ} (a₀ : N) (hrow : ∀ τ, 0 < ∑ a, w τ a) :
    ∑ σ, integratedPost w σ * condNuis w a₀ σ = (∑ σ, w σ a₀) / ∑ σ, ∑ a, w σ a := by
  rw [Finset.sum_congr rfl fun σ _ => integratedPost_mul_condNuis a₀ hrow σ, ← Finset.sum_div]

/-- **The plug-in posterior is the integrated posterior tilted by `condNuis`.** -/
theorem plugPost_eq_tilt (w : T → N → ℝ) (a₀ : N) (hrow : ∀ τ, 0 < ∑ a, w τ a)
    (hcol : 0 < ∑ σ, w σ a₀) :
    plugPost w a₀ = tilt (integratedPost w) (condNuis w a₀) := by
  have h2 : (∑ σ, ∑ a, w σ a) ≠ 0 := (sum_sum_pos hrow).ne'
  have hc : (∑ σ, w σ a₀) ≠ 0 := hcol.ne'
  funext τ
  unfold tilt plugPost
  rw [integratedPost_mul_condNuis a₀ hrow τ, sum_integratedPost_mul_condNuis a₀ hrow]
  field_simp

/-- **Exact log-odds identity.**  Conditioning on one alignment and model shifts the topology
log-odds by exactly the log-ratio of `p(Â, M̂ | S, ·)`.  So the plug-in and integrated analyses
agree on `τ` versus `τ'` precisely when the chosen pair is equally plausible under both. -/
theorem logOdds_shift (w : T → N → ℝ) (a₀ : N) (τ τ' : T)
    (hrow : ∀ σ, 0 < ∑ a, w σ a) (hcol : 0 < ∑ σ, w σ a₀)
    (hi : 0 < integratedPost w τ) (hi' : 0 < integratedPost w τ')
    (hc : 0 < condNuis w a₀ τ) (hc' : 0 < condNuis w a₀ τ') :
    log (plugPost w a₀ τ) - log (plugPost w a₀ τ')
      = (log (integratedPost w τ) - log (integratedPost w τ'))
        + (log (condNuis w a₀ τ) - log (condNuis w a₀ τ')) := by
  have hZ : 0 < ∑ σ, integratedPost w σ * condNuis w a₀ σ := by
    rw [sum_integratedPost_mul_condNuis a₀ hrow]
    exact div_pos hcol (sum_sum_pos hrow)
  have hval : ∀ σ, plugPost w a₀ σ
      = integratedPost w σ * condNuis w a₀ σ / ∑ ρ, integratedPost w ρ * condNuis w a₀ ρ := by
    intro σ
    rw [plugPost_eq_tilt w a₀ hrow hcol]
    rfl
  rw [hval τ, hval τ', log_div (by positivity) hZ.ne', log_div (by positivity) hZ.ne',
    log_mul hi.ne' hc.ne', log_mul hi'.ne' hc'.ne']
  ring

lemma sum_integratedPost {w : T → N → ℝ} (hrow : ∀ τ, 0 < ∑ a, w τ a) :
    ∑ τ, integratedPost w τ = 1 := by
  unfold integratedPost
  rw [← Finset.sum_div, div_self (sum_sum_pos hrow).ne']

lemma sum_plugPost {w : T → N → ℝ} (a₀ : N) (hcol : 0 < ∑ σ, w σ a₀) :
    ∑ τ, plugPost w a₀ τ = 1 := by
  unfold plugPost
  rw [← Finset.sum_div, div_self hcol.ne']

/-- **How much integrating over the alignment and the model matters, for the topology.**
If `p(Â, M̂ | S, τ)` spans a factor of at most `exp Ω` across topologies, then *every* clade
probability computed from the fixed alignment and model differs from the fully integrated one by
at most `tanh (Ω/4)`.  The bound is sharp, and it is uniform over clades. -/
theorem abs_cladeProb_sub_le (w : T → N → ℝ) (a₀ : N)
    (hrow : ∀ τ, 0 < ∑ a, w τ a) (hcol : 0 < ∑ σ, w σ a₀)
    {α Ω : ℝ} (hα : 0 < α) (hΩ : 0 ≤ Ω)
    (hspan : ∀ τ, α ≤ condNuis w a₀ τ ∧ condNuis w a₀ τ ≤ α * Real.exp Ω)
    (A : Finset T) :
    |(∑ τ ∈ A, plugPost w a₀ τ) - ∑ τ ∈ A, integratedPost w τ| ≤ Real.tanh (Ω / 4) := by
  have hnn : ∀ τ, 0 ≤ integratedPost w τ := fun τ =>
    div_nonneg (hrow τ).le (sum_sum_pos hrow).le
  have h1 := sum_integratedPost hrow (w := w)
  have h2 := sum_plugPost a₀ hcol (w := w)
  calc |(∑ τ ∈ A, plugPost w a₀ τ) - ∑ τ ∈ A, integratedPost w τ|
      ≤ tvDist (plugPost w a₀) (integratedPost w) :=
        abs_sum_sub_le_tvDist (by rw [h1, h2]) A
    _ = tvDist (integratedPost w) (tilt (integratedPost w) (condNuis w a₀)) := by
        rw [plugPost_eq_tilt w a₀ hrow hcol, tvDist_comm]
    _ ≤ Real.tanh (Ω / 4) := tvDist_tilt_le_tanh hnn h1 hα hΩ hspan

end Topology

/-! ### Branch lengths: the integrated posterior as a finite mixture -/

section Mixture

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Mean of a finite mixture with weights `v` and component means `m`. -/
noncomputable def mixMean (v m : N → ℝ) : ℝ := ∑ a, v a * m a

/-- Variance of a finite mixture: `E[θ²] - (E θ)²`, where `E[θ² | a] = s a + (m a)²`. -/
noncomputable def mixVar (v m s : N → ℝ) : ℝ :=
  (∑ a, v a * (s a + (m a) ^ 2)) - (mixMean v m) ^ 2

/-- **Law of total variance** for a finite mixture: the integrated posterior variance is the
average within-component variance plus the between-component variance of the means. -/
theorem mixVar_eq (v m s : N → ℝ) (hv : ∑ a, v a = 1) :
    mixVar v m s = (∑ a, v a * s a) + ∑ a, v a * (m a - mixMean v m) ^ 2 := by
  have h1 : ∑ a, v a * (m a - mixMean v m) ^ 2
      = (∑ a, v a * (m a) ^ 2) - (mixMean v m) ^ 2 := by
    have hexp : ∀ a, v a * (m a - mixMean v m) ^ 2
        = v a * (m a) ^ 2 - 2 * mixMean v m * (v a * m a)
          + (mixMean v m) ^ 2 * v a := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => hexp a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hv, mul_one]
    unfold mixMean
    ring
  have h2 : ∑ a, v a * (s a + (m a) ^ 2)
      = (∑ a, v a * s a) + ∑ a, v a * (m a) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold mixVar
  rw [h1, h2]
  ring

/-- **The plug-in posterior understates branch-length uncertainty**, by exactly the
between-component variance.  Unlike sampling error this factor does not vanish as sites are
added. -/
theorem within_le_mixVar (v m s : N → ℝ) (hv : ∑ a, v a = 1) (hv0 : ∀ a, 0 ≤ v a) :
    (∑ a, v a * s a) ≤ mixVar v m s := by
  rw [mixVar_eq v m s hv]
  have : 0 ≤ ∑ a, v a * (m a - mixMean v m) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hv0 a) (sq_nonneg _)
  linarith

/-- **Branch-length mean shift.**  Integrating over `(alignment, model)` moves the posterior mean
by at most `(1 - v a₀) · D`, where `v a₀` is the posterior weight of the chosen pair and `D` bounds
the spread of the component means. -/
theorem abs_mixMean_sub_le (v m : N → ℝ) (hv0 : ∀ a, 0 ≤ v a) (hv : ∑ a, v a = 1)
    (a₀ : N) {D : ℝ} (hD : ∀ a, |m a - m a₀| ≤ D) :
    |mixMean v m - m a₀| ≤ (1 - v a₀) * D := by
  have key : mixMean v m - m a₀ = ∑ a, v a * (m a - m a₀) := by
    unfold mixMean
    rw [Finset.sum_congr rfl fun a _ =>
        (by ring : v a * (m a - m a₀) = v a * m a - v a * m a₀),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hv, one_mul]
  have herase : ∑ a, v a * |m a - m a₀| = ∑ a ∈ univ.erase a₀, v a * |m a - m a₀| := by
    rw [← Finset.add_sum_erase _ _ (mem_univ a₀)]
    simp
  have hvsum : ∑ a ∈ univ.erase a₀, v a = 1 - v a₀ := by
    have := Finset.add_sum_erase (univ : Finset N) v (mem_univ a₀)
    rw [hv] at this
    linarith
  rw [key]
  calc |∑ a, v a * (m a - m a₀)| ≤ ∑ a, |v a * (m a - m a₀)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, v a * |m a - m a₀| :=
        Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (hv0 a)]
    _ = ∑ a ∈ univ.erase a₀, v a * |m a - m a₀| := herase
    _ ≤ ∑ a ∈ univ.erase a₀, v a * D :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hD a) (hv0 a)
    _ = (1 - v a₀) * D := by rw [← Finset.sum_mul, hvsum]

end Mixture

end ShaliziPhylo
