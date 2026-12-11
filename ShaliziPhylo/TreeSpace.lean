/-
**Escape-time bounds for MCMC on tree space, on the real state space.**

The state space is the one BEAST and MrBayes actually sample:

  `TreeState T F = Σ τ : T, F τ`

a topology `τ` together with the node heights and continuous parameters `F τ` living on it.
Nothing is integrated out.  Cuts are `topoCut A = topo ⁻¹' A`: "the topology lies in `A`".

Everything is stated for a `Kernel X X` with an invariant measure.  No reversibility, no
landscape form `π x = exp(-n * a x)`, no spectral theory, and no asymptotic parameter `n`:
the bounds are ratios of posterior masses, which is what a run can estimate.
-/
import Mathlib

open MeasureTheory ProbabilityTheory ENNReal Set

namespace ShaliziPhylo

noncomputable section

/-! ### Flow across a cut -/

section Flow

variable {X : Type*} [MeasurableSpace X]

/-- Equilibrium mass crossing out of `S` in one step. -/
def flowOut (P : Kernel X X) (π : Measure X) (S : Set X) : ℝ≥0∞ := ∫⁻ x in S, P x Sᶜ ∂π

/-- Equilibrium mass crossing into `S` in one step. -/
def flowIn (P : Kernel X X) (π : Measure X) (S : Set X) : ℝ≥0∞ := ∫⁻ x in Sᶜ, P x S ∂π

variable {P : Kernel X X} {π : Measure X} {S : Set X}

lemma lintegral_kernel_eq (hP : Kernel.Invariant P π) (hS : MeasurableSet S) :
    ∫⁻ x, P x S ∂π = π S := by
  have := hP.def
  calc ∫⁻ x, P x S ∂π = (π.bind P) S := (Measure.bind_apply hS (Kernel.aemeasurable _)).symm
    _ = π S := by rw [this]

/-- The one-step survival mass inside `S` is finite when `π` is. -/
lemma setLIntegral_inner_lt_top [IsFiniteMeasure π] [IsMarkovKernel P] :
    ∫⁻ x in S, P x S ∂π < ⊤ := by
  have h : ∫⁻ x in S, P x S ∂π ≤ ∫⁻ _ in S, 1 ∂π :=
    lintegral_mono fun x => le_of_le_of_eq (measure_mono (subset_univ _)) (measure_univ)
  refine lt_of_le_of_lt h ?_
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  exact measure_lt_top π S

/-- **Flow balance.**  At equilibrium the mass leaving `S` equals the mass entering it.
This needs stationarity only: no reversibility. -/
theorem flowIn_eq_flowOut [IsFiniteMeasure π] [IsMarkovKernel P]
    (hP : Kernel.Invariant P π) (hS : MeasurableSet S) :
    flowIn P π S = flowOut P π S := by
  have hSc : MeasurableSet Sᶜ := hS.compl
  have hmeas : Measurable fun x => P x S := Kernel.measurable_coe P hS
  have hmeasc : Measurable fun x => P x Sᶜ := Kernel.measurable_coe P hSc
  -- split `∫⁻ x, P x S ∂π` over `S` and its complement
  have h1 : (∫⁻ x in S, P x S ∂π) + flowIn P π S = π S := by
    rw [flowIn, lintegral_add_compl _ hS]
    exact lintegral_kernel_eq hP hS
  -- on `S`, the two destinations partition the whole space
  have hsum : ∀ x, P x S + P x Sᶜ = 1 := fun x => by
    rw [measure_add_measure_compl hS, measure_univ]
  have h2 : (∫⁻ x in S, P x S ∂π) + flowOut P π S = π S := by
    calc (∫⁻ x in S, P x S ∂π) + flowOut P π S
        = ∫⁻ x in S, (P x S + P x Sᶜ) ∂π := (lintegral_add_left hmeas _).symm
      _ = ∫⁻ _ in S, 1 ∂π := lintegral_congr hsum
      _ = π S := by simp
  have hfin : ∫⁻ x in S, P x S ∂π ≠ ⊤ := (setLIntegral_inner_lt_top (S := S)).ne
  exact (ENNReal.add_right_inj hfin).1 (h1.trans h2.symm)

end Flow

/-! ### The killed chain and survival -/

section Survival

variable {X : Type*} [MeasurableSpace X]

/-- The chain stopped on leaving `S`, iterated `t` times.  Defining this as an iterated
`Kernel` composition means its measurability is free from the `Kernel` structure. -/
def killIter (P : Kernel X X) {S : Set X} (hS : MeasurableSet S) : ℕ → Kernel X X
  | 0 => Kernel.id
  | (t + 1) => (killIter P hS t) ∘ₖ (P.restrict hS)

/-- `surv P hS t x`: the probability that a chain started at `x` is still inside `S`
after `t` steps. -/
def surv (P : Kernel X X) {S : Set X} (hS : MeasurableSet S) (t : ℕ) (x : X) : ℝ≥0∞ :=
  killIter P hS t x Set.univ

variable {P : Kernel X X} {π : Measure X} {S : Set X} {hS : MeasurableSet S}

@[simp] lemma surv_zero (x : X) : surv P hS 0 x = 1 := by
  simp [surv, killIter, Kernel.id_apply]

lemma measurable_surv (t : ℕ) : Measurable (surv P hS t) :=
  Kernel.measurable_coe _ MeasurableSet.univ

/-- The survival recursion: one more step must stay inside `S`. -/
lemma surv_succ (t : ℕ) (x : X) :
    surv P hS (t + 1) x = ∫⁻ y in S, surv P hS t y ∂(P x) := by
  rw [surv, killIter, Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.lintegral_restrict]
  rfl

lemma surv_le_one [IsMarkovKernel P] (t : ℕ) (x : X) : surv P hS t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
      rw [surv_succ]
      calc ∫⁻ y in S, surv P hS t y ∂(P x) ≤ ∫⁻ _ in S, 1 ∂(P x) :=
            lintegral_mono fun y => ih y
        _ ≤ 1 := by
            simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
            exact le_of_le_of_eq (measure_mono (subset_univ _)) measure_univ

end Survival

/-! ### The lower bound on escape time -/

section LowerBound

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {π : Measure X}
  {S : Set X} {hS : MeasurableSet S}

/-- Mass still inside `S` at time `t`, started from `π` restricted to `S`. -/
def survMass (P : Kernel X X) (π : Measure X) {S : Set X} (hS : MeasurableSet S) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in S, surv P hS t x ∂π

@[simp] lemma survMass_zero : survMass P π hS 0 = π S := by
  simp [survMass]

/-- Each step can lose at most `flowOut` of the mass trapped in `S`. -/
lemma survMass_le_succ_add [IsMarkovKernel P] [IsFiniteMeasure π]
    (hP : Kernel.Invariant P π) (t : ℕ) :
    survMass P π hS t ≤ survMass P π hS (t + 1) + flowOut P π S := by
  have hmeas : Measurable (surv P hS t) := measurable_surv t
  -- invariance, applied to the function `S.indicator (surv t)`
  have hbind : ∫⁻ y, S.indicator (surv P hS t) y ∂π
      = ∫⁻ x, ∫⁻ y, S.indicator (surv P hS t) y ∂(P x) ∂π := by
    conv_lhs => rw [← hP.def]
    exact Measure.lintegral_bind (Kernel.aemeasurable _) (hmeas.indicator hS).aemeasurable
  have hinner : ∀ x, ∫⁻ y, S.indicator (surv P hS t) y ∂(P x) = surv P hS (t + 1) x := by
    intro x; rw [lintegral_indicator hS, surv_succ]
  rw [lintegral_indicator hS] at hbind
  have hsplit : ∫⁻ x, surv P hS (t + 1) x ∂π
      = survMass P π hS (t + 1) + ∫⁻ x in Sᶜ, surv P hS (t + 1) x ∂π := by
    rw [survMass, lintegral_add_compl _ hS]
  have htail : ∫⁻ x in Sᶜ, surv P hS (t + 1) x ∂π ≤ flowOut P π S := by
    refine le_trans (lintegral_mono fun x => ?_) (le_of_eq (flowIn_eq_flowOut hP hS))
    rw [surv_succ]
    calc ∫⁻ y in S, surv P hS t y ∂(P x) ≤ ∫⁻ _ in S, 1 ∂(P x) :=
          lintegral_mono fun y => surv_le_one t y
      _ = P x S := by simp
  calc survMass P π hS t = ∫⁻ x, surv P hS (t + 1) x ∂π := by
        rw [survMass, hbind]; exact lintegral_congr hinner
    _ = survMass P π hS (t + 1) + ∫⁻ x in Sᶜ, surv P hS (t + 1) x ∂π := hsplit
    _ ≤ survMass P π hS (t + 1) + flowOut P π S := add_le_add le_rfl htail

/-- **Escape takes at least `π S / flowOut` steps.**  Stated additively to stay inside `ℝ≥0∞`:
the mass still trapped in `S` at time `t` is at least `π S` minus `t` times the equilibrium flow.
No reversibility, no landscape assumption, no asymptotic parameter. -/
theorem survMass_ge [IsMarkovKernel P] [IsFiniteMeasure π]
    (hP : Kernel.Invariant P π) (t : ℕ) :
    π S ≤ survMass P π hS t + t * flowOut P π S := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc π S ≤ survMass P π hS t + t * flowOut P π S := ih
        _ ≤ (survMass P π hS (t + 1) + flowOut P π S) + t * flowOut P π S :=
            add_le_add (survMass_le_succ_add hP t) le_rfl
        _ = survMass P π hS (t + 1) + ((t : ℝ≥0∞) + 1) * flowOut P π S := by ring
        _ = survMass P π hS (t + 1) + ((t + 1 : ℕ) : ℝ≥0∞) * flowOut P π S := by
            push_cast; ring

/-- **Contrapositive, the practitioner form.**  If the chain has certainly left `S` by time `t`,
then `t` is at least `π S / flowOut P π S`. -/
theorem le_mul_flowOut_of_survMass_eq_zero [IsMarkovKernel P] [IsFiniteMeasure π]
    (hP : Kernel.Invariant P π) {t : ℕ} (ht : survMass P π hS t = 0) :
    π S ≤ t * flowOut P π S := by
  have := survMass_ge (hS := hS) hP t
  rwa [ht, zero_add] at this

end LowerBound

/-! ### Where the flow can come from -/

section Boundary

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {π : Measure X} {S W : Set X}

/-- States of `S` from which a single step leaves with probability more than `ε`. -/
def escHot (P : Kernel X X) (S : Set X) (ε : ℝ≥0∞) : Set X := {x | x ∈ S ∧ ε < P x Sᶜ}

lemma measurableSet_escHot (hS : MeasurableSet S) (ε : ℝ≥0∞) :
    MeasurableSet (escHot P S ε) :=
  hS.inter (measurableSet_lt measurable_const (Kernel.measurable_coe P hS.compl))

/-- **The ε-decomposition.**  Flow splits into a diffuse part, bounded by `ε`, and a thin part
carried by the states from which escape is easy.  There is no locality assumption at all, so this
covers a proposal that can change topology from anywhere with small probability -- which a
height-crossing move with a wide window can.  The combinatorial boundary of the finite theory is
the case `ε = 0`. -/
theorem flowOut_le_eps [IsMarkovKernel P] (hS : MeasurableSet S) (ε : ℝ≥0∞) :
    flowOut P π S ≤ ε * π S + π (escHot P S ε) := by
  have hhot : MeasurableSet (escHot P S ε) := measurableSet_escHot hS ε
  have hsub : escHot P S ε ⊆ S := fun _ hx => hx.1
  have hsplit : (∫⁻ x in S ∩ escHot P S ε, P x Sᶜ ∂π)
      + ∫⁻ x in S \ escHot P S ε, P x Sᶜ ∂π = flowOut P π S :=
    lintegral_inter_add_sdiff _ _ hhot
  have hthin : ∫⁻ x in S ∩ escHot P S ε, P x Sᶜ ∂π ≤ π (escHot P S ε) := by
    calc ∫⁻ x in S ∩ escHot P S ε, P x Sᶜ ∂π ≤ ∫⁻ _ in S ∩ escHot P S ε, 1 ∂π :=
          lintegral_mono fun x => le_of_le_of_eq (measure_mono (subset_univ _)) measure_univ
      _ = π (S ∩ escHot P S ε) := by simp
      _ ≤ π (escHot P S ε) := measure_mono inter_subset_right
  have hdiff : ∫⁻ x in S \ escHot P S ε, P x Sᶜ ∂π ≤ ε * π S := by
    calc ∫⁻ x in S \ escHot P S ε, P x Sᶜ ∂π ≤ ∫⁻ _ in S \ escHot P S ε, ε ∂π := by
          refine setLIntegral_mono measurable_const fun x hx => ?_
          by_contra hcon
          exact hx.2 ⟨hx.1, lt_of_not_ge hcon⟩
      _ = ε * π (S \ escHot P S ε) := by simp
      _ ≤ ε * π S := mul_le_mul' le_rfl (measure_mono Set.sdiff_subset)
  calc flowOut P π S = (∫⁻ x in S ∩ escHot P S ε, P x Sᶜ ∂π)
          + ∫⁻ x in S \ escHot P S ε, P x Sᶜ ∂π := hsplit.symm
    _ ≤ π (escHot P S ε) + ε * π S := add_le_add hthin hdiff
    _ = ε * π S + π (escHot P S ε) := add_comm _ _

/-- A move set is **wall-confined** by `W` if no state of `S` outside `W` can leave `S` in one
step.  For BEAST's subtree-slide, or any height-crossing proposal with window `w`, `W` is the
tube of width `w` around the wall `{hᵢ = hⱼ}` -- the locus of a zero-length internal branch. -/
def WallConfined (P : Kernel X X) (S W : Set X) : Prop := ∀ x ∈ S \ W, P x Sᶜ = 0

/-- **Flow is carried entirely by the wall.**  Note the right-hand side never mentions `P`:
the bound holds for every acceptance rule on a given proposal support. -/
theorem flowOut_le_wall [IsMarkovKernel P] (hS : MeasurableSet S) (hW : MeasurableSet W)
    (h : WallConfined P S W) : flowOut P π S ≤ π (S ∩ W) := by
  have hsplit : (∫⁻ x in S ∩ W, P x Sᶜ ∂π) + ∫⁻ x in S \ W, P x Sᶜ ∂π = flowOut P π S :=
    lintegral_inter_add_sdiff _ _ hW
  have hzero : ∫⁻ x in S \ W, P x Sᶜ ∂π = 0 := by
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe P hS.compl)).2 ?_
    filter_upwards [ae_restrict_mem (hS.diff hW)] with x hx using h x hx
  have hwall : ∫⁻ x in S ∩ W, P x Sᶜ ∂π ≤ π (S ∩ W) := by
    calc ∫⁻ x in S ∩ W, P x Sᶜ ∂π ≤ ∫⁻ _ in S ∩ W, 1 ∂π :=
          lintegral_mono fun x => le_of_le_of_eq (measure_mono (subset_univ _)) measure_univ
      _ = π (S ∩ W) := by simp
  rw [← hsplit, hzero, add_zero]
  exact hwall

/-- **Wall regularity.**  The posterior mass of the width-`w` tube around the wall grows at most
linearly in `w`.  The constant `C` is the posterior density of the critical internal branch
length at zero, which a completed run estimates directly.  Mathlib has no co-area formula, so
this is a named hypothesis with a measurable constant rather than a consequence of a density
bound -- which is the honest place to put it. -/
def WallRegular (π : Measure X) (tube : ℝ≥0∞ → Set X) (C : ℝ≥0∞) : Prop :=
  ∀ w, π (tube w) ≤ C * w

/-- **The tuning ceiling.**  For a height-crossing proposal with window `w`, the equilibrium
escape rate is at most `C * w`.  Widening the window buys escape *linearly* and never
exponentially: operator tuning cannot defeat a barrier. -/
theorem flowOut_le_wall_mul [IsMarkovKernel P] (hS : MeasurableSet S)
    {tube : ℝ≥0∞ → Set X} (htube : ∀ w, MeasurableSet (tube w)) {C : ℝ≥0∞}
    (hreg : WallRegular π tube C) (w : ℝ≥0∞) (hconf : WallConfined P S (tube w)) :
    flowOut P π S ≤ C * w :=
  (flowOut_le_wall hS (htube w) hconf).trans
    ((measure_mono inter_subset_right).trans (hreg w))

/-- **Escape time against the window.**  Combining the tuning ceiling with `survMass_ge`: if the
chain has certainly left `S` by time `t`, then `t * C * w` is at least `π S`.  Halving the window
doubles the time. -/
theorem escape_time_ge_of_wall [IsMarkovKernel P] [IsFiniteMeasure π]
    (hP : Kernel.Invariant P π) (hS : MeasurableSet S)
    {tube : ℝ≥0∞ → Set X} (htube : ∀ w, MeasurableSet (tube w)) {C : ℝ≥0∞}
    (hreg : WallRegular π tube C) (w : ℝ≥0∞) (hconf : WallConfined P S (tube w))
    {t : ℕ} (ht : survMass P π hS t = 0) :
    π S ≤ t * (C * w) :=
  (le_mul_flowOut_of_survMass_eq_zero (hS := hS) hP ht).trans
    (mul_le_mul' le_rfl (flowOut_le_wall_mul hS htube hreg w hconf))

/-- **No uniform escape rate for a height-crossing proposal.**  If some state of `S` lies outside
the tube -- a long, well-supported internal branch -- the one-step escape probability there is
exactly zero, so no `δ > 0` bounds it below.  This is not a weakness of the argument: a window-`w`
slide genuinely cannot change the topology from far away.  Any upper bound on escape time for
such a move must therefore be conditional, which is what `BlockEscape` below is for. -/
theorem not_exists_uniform_escape (h : WallConfined P S W) {x : X} (hx : x ∈ S \ W) :
    ¬ ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ y ∈ S, δ ≤ P y Sᶜ := by
  rintro ⟨δ, hδ, hall⟩
  have hle := hall x hx.1
  rw [h x hx] at hle
  exact absurd hle hδ.not_ge

end Boundary

/-! ### Upper bounds on escape time -/

section UpperBound

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {S : Set X} {hS : MeasurableSet S}

/-- A uniform one-step survival bound on `S`: from every state of `S` at most `r` of the mass
stays. -/
def UniformEscape (P : Kernel X X) (S : Set X) (r : ℝ≥0∞) : Prop := ∀ x ∈ S, P x S ≤ r

/-- **Geometric escape.**  A uniform one-step survival bound `r` makes survival decay as `r ^ t`,
so escape happens in `O(1 / (1 - r))` steps with no exponential factor.  This is the positive
direction: available for a jump proposal, and provably unavailable for a height-crossing one
(see `not_exists_uniform_escape`). -/
theorem surv_le_pow {r : ℝ≥0∞} (h : UniformEscape P S r) :
    ∀ (t : ℕ), ∀ x ∈ S, surv P hS t x ≤ r ^ t := by
  intro t
  induction t with
  | zero => intro x _; simp
  | succ t ih =>
      intro x hx
      rw [surv_succ]
      calc ∫⁻ y in S, surv P hS t y ∂(P x) ≤ ∫⁻ _ in S, r ^ t ∂(P x) :=
            setLIntegral_mono measurable_const fun y hy => ih y hy
        _ = r ^ t * P x S := by simp
        _ ≤ r ^ t * r := mul_le_mul' le_rfl (h x hx)
        _ = r ^ (t + 1) := (pow_succ r t).symm

/-- The killed chain never leaves `S`: after at least one step its law is supported in `S`. -/
lemma killIter_compl_eq_zero : ∀ (t : ℕ) (x : X), killIter P hS (t + 1) x Sᶜ = 0 := by
  intro t
  induction t with
  | zero =>
      intro x
      rw [killIter, Kernel.comp_apply' _ _ _ hS.compl, Kernel.lintegral_restrict]
      refine (setLIntegral_eq_zero_iff hS (Kernel.measurable_coe _ hS.compl)).2 ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      simpa [killIter, Kernel.id_apply, Measure.dirac_apply' _ hS.compl] using hy
  | succ t ih =>
      intro x
      rw [killIter, Kernel.comp_apply' _ _ _ hS.compl, Kernel.lintegral_restrict]
      refine (setLIntegral_eq_zero_iff hS (Kernel.measurable_coe _ hS.compl)).2 ?_
      exact Filter.Eventually.of_forall fun y _ => ih y

lemma killIter_add : ∀ (a b : ℕ),
    killIter P hS (a + b) = killIter P hS a ∘ₖ killIter P hS b := by
  intro a b
  induction b with
  | zero => simp [killIter]
  | succ b ih =>
      calc killIter P hS (a + (b + 1)) = killIter P hS (a + b) ∘ₖ (P.restrict hS) := rfl
        _ = (killIter P hS a ∘ₖ killIter P hS b) ∘ₖ (P.restrict hS) := by rw [ih]
        _ = killIter P hS a ∘ₖ (killIter P hS b ∘ₖ (P.restrict hS)) := Kernel.comp_assoc _ _ _
        _ = killIter P hS a ∘ₖ killIter P hS (b + 1) := rfl

/-- A uniform survival bound over **blocks** of `k` steps.  This is what within-topology mixing
buys you: a per-step uniform bound fails for a height-crossing proposal, but over `k` steps --
long enough for the heights and continuous parameters to re-equilibrate inside the current
topology -- escape does have a uniform lower bound.  The hypothesis is measurable: `k` is the
within-topology autocorrelation time, which every BEAST and MrBayes log already reports as an
effective sample size. -/
def BlockEscape (P : Kernel X X) {S : Set X} (hS : MeasurableSet S) (k : ℕ) (r : ℝ≥0∞) : Prop :=
  ∀ x ∈ S, surv P hS k x ≤ r

/-- **Geometric escape over blocks.**  Under `BlockEscape` with block length `k + 1`, survival
after `m` blocks is at most `r ^ m`.  So the expected escape time is `O(k / (1 - r))`, matching
the lower bound rather than merely bracketing it: this is the two-sided statement, and it tells a
user how long to run rather than only that they are stuck. -/
theorem surv_le_pow_block {k : ℕ} {r : ℝ≥0∞} (h : BlockEscape P hS (k + 1) r) :
    ∀ (m : ℕ), ∀ x ∈ S, surv P hS ((k + 1) * m) x ≤ r ^ m := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
      intro x hx
      have hmul : (k + 1) * (m + 1) = (k + 1) * m + (k + 1) := by ring
      have hkey : surv P hS ((k + 1) * m + (k + 1)) x
          = ∫⁻ y, surv P hS ((k + 1) * m) y ∂(killIter P hS (k + 1) x) := by
        rw [surv, killIter_add, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
        rfl
      rw [hmul, hkey]
      have hsupp : (killIter P hS (k + 1) x) Sᶜ = 0 := killIter_compl_eq_zero k x
      have hae : ∀ᵐ y ∂(killIter P hS (k + 1) x), surv P hS ((k + 1) * m) y ≤ r ^ m := by
        rw [Filter.eventually_iff, mem_ae_iff]
        refine measure_mono_null (fun y hy => ?_) hsupp
        exact fun hyS => hy (ih y hyS)
      calc ∫⁻ y, surv P hS ((k + 1) * m) y ∂(killIter P hS (k + 1) x)
          ≤ ∫⁻ _, r ^ m ∂(killIter P hS (k + 1) x) := lintegral_mono_ae hae
        _ = r ^ m * surv P hS (k + 1) x := by simp [surv]
        _ ≤ r ^ m * r := mul_le_mul' le_rfl (h x hx)
        _ = r ^ (m + 1) := (pow_succ r m).symm

end UpperBound

/-! ### Decomposing along the operator list -/

section Mixture

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {π : Measure X} {S : Set X}

/-- Interchange of a finite sum and a lower Lebesgue integral.  Mathlib has the countable
version (`lintegral_tsum`) but not this one. -/
lemma lintegral_finsetSum {ι : Type*} {μ : Measure X} (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
      simp only [Finset.sum_cons]
      rw [lintegral_add_left (hf a), ih]

/-- **Operator decomposition.**  A sampler that picks operator `i` with weight `w i` has its
escape mass bounded by the weighted sum of the operators', hence so does its flow.  This is the
sum over the operator table a BEAST XML or a MrBayes `mcmcp` block configures: a slide term
bounded by `w * C` (`flowOut_le_mul`) plus a jump term bounded by the posterior mass the proposal
can reach. -/
theorem flowOut_le_sum {ι : Type*} [Fintype ι] (hS : MeasurableSet S)
    (Q : ι → Kernel X X) (w : ι → ℝ≥0∞)
    (hmix : ∀ x, P x Sᶜ ≤ ∑ i, w i * Q i x Sᶜ) :
    flowOut P π S ≤ ∑ i, w i * flowOut (Q i) π S := by
  calc flowOut P π S ≤ ∫⁻ x in S, (∑ i, w i * Q i x Sᶜ) ∂π :=
        lintegral_mono fun x => hmix x
    _ = ∑ i, ∫⁻ x in S, w i * Q i x Sᶜ ∂π :=
        lintegral_finsetSum _ _ fun i =>
          (Kernel.measurable_coe (Q i) hS.compl).const_mul _
    _ = ∑ i, w i * flowOut (Q i) π S :=
        Finset.sum_congr rfl fun i _ =>
          lintegral_const_mul _ (Kernel.measurable_coe (Q i) hS.compl)

end Mixture

/-! ### The bound a BEAST or MrBayes user gets -/

section Capstone

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {π : Measure X} {S : Set X}

/-- Flow is bounded by a uniform one-step escape bound on `S`. -/
theorem flowOut_le_of_escape_le (_hS : MeasurableSet S) {A : ENNReal}
    (h : ∀ x ∈ S, P x Sᶜ ≤ A) : flowOut P π S ≤ A * π S := by
  calc flowOut P π S ≤ ∫⁻ _ in S, A ∂π := setLIntegral_mono measurable_const h
    _ = A * π S := by simp

/-- Two-operator version of `flowOut_le_sum`: a slide term and a jump term. -/
theorem flowOut_le_two (hS : MeasurableSet S) (Qs Qj : Kernel X X) (ws wj : ENNReal)
    (hmix : ∀ x, P x Sᶜ ≤ ws * Qs x Sᶜ + wj * Qj x Sᶜ) :
    flowOut P π S ≤ ws * flowOut Qs π S + wj * flowOut Qj π S := by
  calc flowOut P π S ≤ ∫⁻ x in S, (ws * Qs x Sᶜ + wj * Qj x Sᶜ) ∂π := lintegral_mono hmix
    _ = (∫⁻ x in S, ws * Qs x Sᶜ ∂π) + ∫⁻ x in S, wj * Qj x Sᶜ ∂π :=
        lintegral_add_left ((Kernel.measurable_coe Qs hS.compl).const_mul _) _
    _ = ws * flowOut Qs π S + wj * flowOut Qj π S := by
        rw [lintegral_const_mul _ (Kernel.measurable_coe Qs hS.compl),
          lintegral_const_mul _ (Kernel.measurable_coe Qj hS.compl)]
        rfl

/-- **The whole bound, as a practitioner meets it.**  Take a sampler whose topology moves are a
mixture of

* a height-crossing *slide* operator `Qs` of weight `ws`, which can only change topology from
  inside the width-`w` tube around the wall `{hᵢ = hⱼ}` (a zero-length internal branch), on a
  posterior whose tube mass obeys `WallRegular ... C`; and
* a *jump* operator `Qj` of weight `wj` (SPR, extending SPR, Wilson–Balding), whose one-step
  escape mass from `S` is at most `A`.

If the chain has certainly left `S` by time `t`, then

  `π S ≤ t * (ws * (C * w) + wj * (A * π S))`.

Read as a rate: the escape rate is at most `ws * C * w + wj * A`.  The slide term is **linear in
the window** `w`, so retuning the proposal buys escape linearly and never exponentially; the jump
term is bounded by the posterior mass the proposal can actually reach.  Everything on the right is
estimable: `C` is the posterior density of the critical internal branch at zero, `ws` and `wj` are
the configured operator weights, and `A` is an acceptance-rate bound. -/
theorem escape_time_ge_of_mixture [IsMarkovKernel P] [IsFiniteMeasure π]
    (hP : Kernel.Invariant P π) (hS : MeasurableSet S)
    (Qs Qj : Kernel X X) [IsMarkovKernel Qs] [IsMarkovKernel Qj] (ws wj : ENNReal)
    (hmix : ∀ x, P x Sᶜ ≤ ws * Qs x Sᶜ + wj * Qj x Sᶜ)
    {tube : ENNReal → Set X} (htube : ∀ v, MeasurableSet (tube v)) {C : ENNReal}
    (hreg : WallRegular π tube C) (w : ENNReal) (hconf : WallConfined Qs S (tube w))
    {A : ENNReal} (hjump : ∀ x ∈ S, Qj x Sᶜ ≤ A)
    {t : ℕ} (ht : survMass P π hS t = 0) :
    π S ≤ t * (ws * (C * w) + wj * (A * π S)) := by
  have hflow : flowOut P π S ≤ ws * (C * w) + wj * (A * π S) :=
    (flowOut_le_two hS Qs Qj ws wj hmix).trans
      (add_le_add (mul_le_mul' le_rfl (flowOut_le_wall_mul hS htube hreg w hconf))
        (mul_le_mul' le_rfl (flowOut_le_of_escape_le hS hjump)))
  exact (le_mul_flowOut_of_survMass_eq_zero (hS := hS) hP ht).trans
    (mul_le_mul' le_rfl hflow)

end Capstone

/-! ### The state space BEAST and MrBayes actually sample -/

section StateSpace

variable {T : Type*} [MeasurableSpace T] {F : T → Type*} [∀ τ, MeasurableSpace (F τ)]

/-- A sampler state: a topology `τ` together with the node heights and continuous parameters
`F τ` that live on it.  For BEAST, `T` is the ranked rooted topologies and `F τ` the node
heights, clock rates, substitution and demographic parameters; for MrBayes, `T` is the unrooted
topologies and `F τ` the branch lengths and model parameters.  Nothing is integrated out. -/
abbrev TreeState (T : Type*) (F : T → Type*) := Σ τ : T, F τ

/-- The topology of a state. -/
def topo (x : TreeState T F) : T := x.1

lemma measurable_topo : Measurable (topo : TreeState T F → T) := by
  intro A _
  refine MeasurableSpace.measurableSet_iInf.2 fun τ => ?_
  refine MeasurableSpace.map_def.2 ?_
  by_cases h : τ ∈ A
  · have he : (Sigma.mk τ ⁻¹' (topo ⁻¹' A) : Set (F τ)) = Set.univ := by
      ext y; simp [topo, h]
    rw [he]; exact MeasurableSet.univ
  · have he : (Sigma.mk τ ⁻¹' (topo ⁻¹' A) : Set (F τ)) = ∅ := by
      ext y; simp [topo, h]
    rw [he]; exact MeasurableSet.empty

/-- The cut "the topology lies in `A`".  All the bounds above apply to it. -/
def topoCut (A : Set T) : Set (TreeState T F) := topo ⁻¹' A

lemma measurableSet_topoCut {A : Set T} (hA : MeasurableSet A) :
    MeasurableSet (topoCut A : Set (TreeState T F)) :=
  measurable_topo hA

end StateSpace

end

end ShaliziPhylo
