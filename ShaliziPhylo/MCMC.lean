/-
**Bounds for MCMC on tree space.**

A finite reversible-style chain `P` with stationary distribution `π` on a state space `V`
(tree topologies, or topologies paired with branch-length bins).  The posterior has the
*landscape* form `π x = exp (-(n * a x)) / Z`, where `a x` is the per-site profile deficit of
state `x` (so `a = 0` at the optimum and `a τ = Δ τ` elsewhere) and `n` is the number of sites.
By pattern sufficiency (`Patterns.lean`) `a` depends on the data only through the empirical
site-pattern frequencies, so everything here is a statement about one realized alignment.

The core is an elementary bottleneck argument, with no spectral theory:

* `stay`             : probability of remaining in `S` for `t` steps (the sub-stochastic kernel
                       killed on exit, written as a recursion so no path measure is needed).
* `flowIn_eq_flowOut`: equilibrium flow balance across a cut.
* `survival_ge`      : **the bound.**  `π S - t · flow ≤ ∑_{x ∈ S} π x · stay t x`.  Escaping `S`
                       with constant probability takes at least `~ π S / flow` steps.

Then the strategies.  The key structural result is that for a chain confined to a proposal graph
(NNI/SPR/TBR) the flow is bounded by the stationary mass of the *inner boundary* of `S`, with no
reference to `P` beyond its support:

* `flowOut_le_bdry`     : `flow ≤ π (∂S)`, for **every** kernel supported on the graph.
* `bdry_ratio_le`       : in landscape form, `π (∂S) / π S ≤ |∂S| · exp (-(n (B - Δ)))`, with `B`
                          the pass height on the boundary and `Δ` the depth of the basin.
* `trapping_local`      : combined.  Survival probability from `π|S` is at least
                          `1 - t · |∂S| · exp (-(n (B - Δ)))`, so escape needs
                          `t ≳ exp (n (B - Δ)) / |∂S|`.  **Uniform over acceptance rules**: no
                          Metropolis–Hastings tuning changes this, only the graph or `π` does.
* `trapping_tempered`   : tempering `a ↦ β a` multiplies the exponent by `β`; the same `β` that
                          repairs calibration under dependence (`Mixing.lean`).
* `flowOut_indep`       : for an ideal global (independence) sampler the flow is `π S · π Sᶜ`, so
                          the certificate carries no `n` at all — the obstruction is locality, not
                          the shape of the posterior.
-/
import Mathlib

open Finset

namespace ShaliziPhylo

namespace MCMC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite Markov kernel `P` with stationary distribution `π`. -/
structure IsChain (P : V → V → ℝ) (π : V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1
  pi_nonneg : ∀ x, 0 ≤ π x
  stat : ∀ y, ∑ x, π x * P x y = π y

variable {P : V → V → ℝ} {π : V → ℝ}

/-- Probability of staying inside `S` for `t` consecutive steps, starting from `x`. -/
def stay (P : V → V → ℝ) (S : Finset V) : ℕ → V → ℝ
  | 0, _ => 1
  | (t + 1), x => ∑ y ∈ S, P x y * stay P S t y

/-- Equilibrium flow out of `S`. -/
noncomputable def flowOut (P : V → V → ℝ) (π : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, π x * P x y

/-- Equilibrium flow into `S`. -/
noncomputable def flowIn (P : V → V → ℝ) (π : V → ℝ) (S : Finset V) : ℝ :=
  ∑ y ∈ S, ∑ x ∈ Sᶜ, π x * P x y

/-! ### Basic properties -/

lemma stay_nonneg (hC : IsChain P π) (S : Finset V) : ∀ t x, 0 ≤ stay P S t x := by
  intro t
  induction t with
  | zero => intro x; simp [stay]
  | succ t ih =>
    intro x
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hC.nonneg x y) (ih y)

lemma stay_le_one (hC : IsChain P π) (S : Finset V) : ∀ t x, stay P S t x ≤ 1 := by
  intro t
  induction t with
  | zero => intro x; simp [stay]
  | succ t ih =>
    intro x
    calc stay P S (t + 1) x = ∑ y ∈ S, P x y * stay P S t y := rfl
      _ ≤ ∑ y ∈ S, P x y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hC.nonneg x y)
      _ = ∑ y ∈ S, P x y := by simp
      _ ≤ ∑ y, P x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun y _ _ => hC.nonneg x y)
      _ = 1 := hC.row x

lemma flowOut_nonneg (hC : IsChain P π) (S : Finset V) : 0 ≤ flowOut P π S :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hC.pi_nonneg x) (hC.nonneg x y)

lemma flowIn_nonneg (hC : IsChain P π) (S : Finset V) : 0 ≤ flowIn P π S :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hC.pi_nonneg x) (hC.nonneg x y)

/-- **Flow balance.**  At equilibrium, what leaves `S` returns to it. -/
theorem flowIn_eq_flowOut (hC : IsChain P π) (S : Finset V) :
    flowIn P π S = flowOut P π S := by
  have hrow' : ∀ x, (∑ y ∈ S, π x * P x y) + (∑ y ∈ Sᶜ, π x * P x y) = π x := by
    intro x
    rw [Finset.sum_add_sum_compl, ← Finset.mul_sum, hC.row x, mul_one]
  have hstat' : ∀ y, (∑ x ∈ S, π x * P x y) + (∑ x ∈ Sᶜ, π x * P x y) = π y := by
    intro y
    rw [Finset.sum_add_sum_compl, hC.stat y]
  have h1 : ∑ y ∈ S, π y = (∑ y ∈ S, ∑ x ∈ S, π x * P x y) + flowIn P π S := by
    unfold flowIn
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => (hstat' y).symm
  have h2 : ∑ x ∈ S, π x = (∑ x ∈ S, ∑ y ∈ S, π x * P x y) + flowOut P π S := by
    unfold flowOut
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (hrow' x).symm
  have hcomm : (∑ y ∈ S, ∑ x ∈ S, π x * P x y) = ∑ x ∈ S, ∑ y ∈ S, π x * P x y :=
    Finset.sum_comm
  rw [hcomm] at h1
  linarith

/-! ### The bottleneck bound -/

/-- **Bottleneck survival bound.**  Starting from `π` restricted to `S`, the chain is still inside
`S` after `t` steps with probability at least `1 - t · flow / π S`.  Hence escaping `S` takes at
least about `π S / flow` steps.  No spectral theory and no reversibility are used — only
stationarity. -/
theorem survival_ge (hC : IsChain P π) (S : Finset V) (t : ℕ) :
    (∑ x ∈ S, π x) - t * flowOut P π S ≤ ∑ x ∈ S, π x * stay P S t x := by
  induction t with
  | zero => simp [stay]
  | succ t ih =>
    have hstat' : ∀ y, (∑ x ∈ S, π x * P x y) = π y - ∑ x ∈ Sᶜ, π x * P x y := by
      intro y
      have : (∑ x ∈ S, π x * P x y) + (∑ x ∈ Sᶜ, π x * P x y) = π y := by
        rw [Finset.sum_add_sum_compl, hC.stat y]
      linarith
    -- one step of the recursion, with the loss written explicitly
    have key : ∑ x ∈ S, π x * stay P S (t + 1) x
        = (∑ y ∈ S, π y * stay P S t y)
          - ∑ y ∈ S, (∑ x ∈ Sᶜ, π x * P x y) * stay P S t y := by
      have e1 : ∑ x ∈ S, π x * stay P S (t + 1) x
          = ∑ y ∈ S, (∑ x ∈ S, π x * P x y) * stay P S t y := by
        have step1 : ∑ x ∈ S, π x * stay P S (t + 1) x
            = ∑ x ∈ S, ∑ y ∈ S, π x * P x y * stay P S t y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show stay P S (t + 1) x = ∑ y ∈ S, P x y * stay P S t y from rfl, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [step1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      rw [e1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hstat' y]
      ring
    -- the loss is at most the total outward flow
    have hloss : ∑ y ∈ S, (∑ x ∈ Sᶜ, π x * P x y) * stay P S t y ≤ flowIn P π S := by
      unfold flowIn
      refine Finset.sum_le_sum fun y _ => ?_
      have hnn : 0 ≤ ∑ x ∈ Sᶜ, π x * P x y :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hC.pi_nonneg x) (hC.nonneg x y)
      calc (∑ x ∈ Sᶜ, π x * P x y) * stay P S t y
          ≤ (∑ x ∈ Sᶜ, π x * P x y) * 1 :=
            mul_le_mul_of_nonneg_left (stay_le_one hC S t y) hnn
        _ = ∑ x ∈ Sᶜ, π x * P x y := mul_one _
    rw [flowIn_eq_flowOut hC S] at hloss
    rw [key]
    push_cast
    linarith

/-- The same bound as a survival *probability*, starting from `π` conditioned on `S`. -/
theorem survival_prob_ge (hC : IsChain P π) (S : Finset V) (hS : 0 < ∑ x ∈ S, π x) (t : ℕ) :
    1 - t * (flowOut P π S / ∑ x ∈ S, π x)
      ≤ (∑ x ∈ S, π x * stay P S t x) / (∑ x ∈ S, π x) := by
  rw [le_div_iff₀ hS,
    show (1 - t * (flowOut P π S / ∑ x ∈ S, π x)) * (∑ x ∈ S, π x)
        = (∑ x ∈ S, π x) - t * flowOut P π S from by field_simp]
  exact survival_ge hC S t

/-! ### Locality: any acceptance rule on a fixed proposal graph -/

/-- Inner boundary of `S`: the states in `S` that have a proposal neighbour outside `S`. -/
def bdry (nbhd : V → Finset V) (S : Finset V) : Finset V :=
  S.filter (fun x => ¬ nbhd x ⊆ S)

/-- **Locality bound.**  If the kernel only moves along the proposal graph, the equilibrium flow
out of `S` is at most the stationary mass of the inner boundary of `S`.  The right-hand side does
not mention `P`, so this holds simultaneously for every Metropolis–Hastings chain built on that
proposal graph, whatever its acceptance rule. -/
theorem flowOut_le_bdry (hC : IsChain P π) {nbhd : V → Finset V}
    (hloc : ∀ x y, P x y ≠ 0 → y ∈ nbhd x) (S : Finset V) :
    flowOut P π S ≤ ∑ x ∈ bdry nbhd S, π x := by
  have hterm : ∀ x ∈ S, (∑ y ∈ Sᶜ, π x * P x y)
      ≤ if x ∈ bdry nbhd S then π x else 0 := by
    intro x hx
    by_cases hb : x ∈ bdry nbhd S
    · rw [if_pos hb]
      calc ∑ y ∈ Sᶜ, π x * P x y = π x * ∑ y ∈ Sᶜ, P x y := by rw [Finset.mul_sum]
        _ ≤ π x * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (hC.pi_nonneg x)
            calc ∑ y ∈ Sᶜ, P x y ≤ ∑ y, P x y :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun y _ _ => hC.nonneg x y)
              _ = 1 := hC.row x
        _ = π x := mul_one _
    · rw [if_neg hb]
      have hsub : nbhd x ⊆ S := by
        by_contra hc
        exact hb (Finset.mem_filter.2 ⟨hx, hc⟩)
      refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
      have hyS : y ∉ S := by simpa using (Finset.mem_compl.1 hy)
      have : P x y = 0 := by
        by_contra hne
        exact hyS (hsub (hloc x y hne))
      rw [this, mul_zero]
  calc flowOut P π S ≤ ∑ x ∈ S, if x ∈ bdry nbhd S then π x else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ x ∈ bdry nbhd S, π x := by
        rw [Finset.sum_ite_mem]
        congr 1
        exact Finset.inter_eq_right.2 (Finset.filter_subset _ _)

/-! ### The landscape form -/

/-- `π x = exp (-(n · a x)) / Z`: the posterior written through the per-site profile deficit `a`.
`Δ` is the depth of the basin `S` (it contains a state with deficit at most `Δ`) and `B` is the
pass height (every boundary state has deficit at least `B`). -/
theorem bdry_ratio_le {a : V → ℝ} {n Z : ℝ} (hZ : 0 < Z) (hn : 0 ≤ n)
    (hpi : ∀ x, π x = Real.exp (-(n * a x)) / Z) (nbhd : V → Finset V) (S : Finset V)
    {Δ B : ℝ} (x₀ : V) (hx₀ : x₀ ∈ S) (hΔ : a x₀ ≤ Δ)
    (hB : ∀ x ∈ bdry nbhd S, B ≤ a x) :
    (∑ x ∈ bdry nbhd S, π x) / (∑ x ∈ S, π x)
      ≤ (bdry nbhd S).card * Real.exp (-(n * (B - Δ))) := by
  have hpos : ∀ x, 0 < π x := fun x => by rw [hpi x]; positivity
  have hden : Real.exp (-(n * Δ)) / Z ≤ ∑ x ∈ S, π x := by
    calc Real.exp (-(n * Δ)) / Z ≤ π x₀ := by
          rw [hpi x₀]
          refine div_le_div_of_nonneg_right ?_ hZ.le
          exact Real.exp_le_exp.2 (by nlinarith)
      _ ≤ ∑ x ∈ S, π x :=
          Finset.single_le_sum (fun x _ => (hpos x).le) hx₀
  have hnum : (∑ x ∈ bdry nbhd S, π x)
      ≤ (bdry nbhd S).card * (Real.exp (-(n * B)) / Z) := by
    calc ∑ x ∈ bdry nbhd S, π x ≤ ∑ _x ∈ bdry nbhd S, Real.exp (-(n * B)) / Z := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [hpi x]
          refine div_le_div_of_nonneg_right ?_ hZ.le
          exact Real.exp_le_exp.2 (by nlinarith [hB x hx])
      _ = (bdry nbhd S).card * (Real.exp (-(n * B)) / Z) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hd : 0 < Real.exp (-(n * Δ)) / Z := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hd hden)]
  calc ∑ x ∈ bdry nbhd S, π x ≤ (bdry nbhd S).card * (Real.exp (-(n * B)) / Z) := hnum
    _ = (bdry nbhd S).card * Real.exp (-(n * (B - Δ))) * (Real.exp (-(n * Δ)) / Z) := by
        rw [show -(n * B) = -(n * (B - Δ)) + -(n * Δ) by ring, Real.exp_add]
        ring
    _ ≤ (bdry nbhd S).card * Real.exp (-(n * (B - Δ))) * ∑ x ∈ S, π x := by
        refine mul_le_mul_of_nonneg_left hden ?_
        positivity

/-! ### Strategies -/

/-- **Trapping bound for any local chain.**  Starting from the posterior restricted to the basin
`S`, the chain is still trapped in `S` after `t` steps with probability at least
`1 - t · |∂S| · exp (-(n (B - Δ)))`.  So escaping takes `t ≳ exp (n (B - Δ)) / |∂S|` steps.

Note what the hypotheses do *not* include: any condition on the acceptance rule.  The bound holds
for every kernel supported on the proposal graph, so tuning proposal weights or acceptance
probabilities cannot remove the obstruction.  Only changing the graph, or changing `π`, can. -/
theorem trapping_local (hC : IsChain P π) {nbhd : V → Finset V}
    (hloc : ∀ x y, P x y ≠ 0 → y ∈ nbhd x) (S : Finset V) {a : V → ℝ} {n Z : ℝ}
    (hZ : 0 < Z) (hn : 0 ≤ n) (hpi : ∀ x, π x = Real.exp (-(n * a x)) / Z)
    {Δ B : ℝ} (x₀ : V) (hx₀ : x₀ ∈ S) (hΔ : a x₀ ≤ Δ)
    (hB : ∀ x ∈ bdry nbhd S, B ≤ a x) (t : ℕ) :
    1 - t * ((bdry nbhd S).card * Real.exp (-(n * (B - Δ))))
      ≤ (∑ x ∈ S, π x * stay P S t x) / (∑ x ∈ S, π x) := by
  have hpos : ∀ x, 0 < π x := fun x => by rw [hpi x]; positivity
  have hS : 0 < ∑ x ∈ S, π x :=
    lt_of_lt_of_le (hpos x₀) (Finset.single_le_sum (fun x _ => (hpos x).le) hx₀)
  have hratio : flowOut P π S / (∑ x ∈ S, π x)
      ≤ (bdry nbhd S).card * Real.exp (-(n * (B - Δ))) := by
    calc flowOut P π S / (∑ x ∈ S, π x)
        ≤ (∑ x ∈ bdry nbhd S, π x) / (∑ x ∈ S, π x) :=
          div_le_div_of_nonneg_right (flowOut_le_bdry hC hloc S) hS.le
      _ ≤ (bdry nbhd S).card * Real.exp (-(n * (B - Δ))) :=
          bdry_ratio_le hZ hn hpi nbhd S x₀ hx₀ hΔ hB
  refine le_trans ?_ (survival_prob_ge hC S hS t)
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith [hratio, ht]

/-- **Tempering.**  Replacing the posterior by its `β`-th power, i.e. `a ↦ β • a`, multiplies the
trapping exponent by `β`.  Under site dependence with inflation `T` the choice `β = 1/T` is the
same one that repairs calibration (`Mixing.lean`): one correction, both pathologies. -/
theorem trapping_tempered (hC : IsChain P π) {nbhd : V → Finset V}
    (hloc : ∀ x y, P x y ≠ 0 → y ∈ nbhd x) (S : Finset V) {a : V → ℝ} {n Z β : ℝ}
    (hZ : 0 < Z) (hn : 0 ≤ n) (hβ : 0 ≤ β)
    (hpi : ∀ x, π x = Real.exp (-(n * (β * a x))) / Z)
    {Δ B : ℝ} (x₀ : V) (hx₀ : x₀ ∈ S) (hΔ : a x₀ ≤ Δ)
    (hB : ∀ x ∈ bdry nbhd S, B ≤ a x) (t : ℕ) :
    1 - t * ((bdry nbhd S).card * Real.exp (-(n * β * (B - Δ))))
      ≤ (∑ x ∈ S, π x * stay P S t x) / (∑ x ∈ S, π x) := by
  have h := trapping_local hC hloc S hZ (by positivity : (0:ℝ) ≤ n * β)
    (a := a) (n := n * β) (by
      intro x
      rw [hpi x]
      congr 2
      ring) x₀ hx₀ hΔ hB t
  exact h

/-- **Ideal global sampler.**  For an independence sampler that proposes from `π` itself, the flow
across any cut is `π S · π Sᶜ`, so the trapping certificate reduces to `t ≳ 1 / π Sᶜ` and carries
no factor `exp (n ·)` at all.  The exponential obstruction comes from *locality* of the proposals,
not from the shape of the posterior. -/
theorem flowOut_indep (hind : ∀ x y, P x y = π y) (S : Finset V) :
    flowOut P π S = (∑ x ∈ S, π x) * ∑ y ∈ Sᶜ, π y := by
  unfold flowOut
  simp_rw [hind]
  rw [Finset.sum_mul_sum]

/-! ### Upper bounds: escape guarantees

The bounds above are all lower bounds on escape time.  Here is the matching positive direction: a
*uniform* one-step escape rate gives geometric escape, with no reference to the landscape at all.
The point of the section is `modeJump_escape`: a sampler whose global proposal `q` covers the
target (`c·π ≤ q ≤ C·π`) escapes every set at a rate carrying no factor `exp (n ·)`, so it
converts the question "does mode jumping work?" into "how well does `q` cover `π`?".
-/

/-- `P` leaves `S` with probability at least `δ` from every state of `S`. -/
def EscapeRate (P : V → V → ℝ) (S : Finset V) (δ : ℝ) : Prop :=
  ∀ x ∈ S, ∑ y ∈ S, P x y ≤ 1 - δ

/-- Reformulation: it is enough to bound the outward one-step mass from below. -/
theorem escapeRate_of_out_ge (hC : IsChain P π) (S : Finset V) {δ : ℝ}
    (h : ∀ x ∈ S, δ ≤ ∑ y ∈ Sᶜ, P x y) : EscapeRate P S δ := by
  intro x hx
  have hsplit : (∑ y ∈ S, P x y) + (∑ y ∈ Sᶜ, P x y) = 1 := by
    rw [Finset.sum_add_sum_compl, hC.row x]
  linarith [h x hx]

/-- **Geometric escape.**  A uniform escape rate `δ` makes the survival probability decay like
`(1 - δ)^t`, so escaping takes `O(1/δ)` steps. -/
theorem stay_le_pow (hC : IsChain P π) (S : Finset V) {δ : ℝ} (hesc : EscapeRate P S δ) :
    ∀ t, ∀ x ∈ S, stay P S t x ≤ (1 - δ) ^ t := by
  intro t
  induction t with
  | zero => intro x _; simp [stay]
  | succ t ih =>
    intro x hx
    have hδ1 : 0 ≤ 1 - δ := by
      have h0 : 0 ≤ ∑ y ∈ S, P x y :=
        Finset.sum_nonneg fun y _ => hC.nonneg x y
      linarith [hesc x hx]
    calc stay P S (t + 1) x = ∑ y ∈ S, P x y * stay P S t y := rfl
      _ ≤ ∑ y ∈ S, P x y * (1 - δ) ^ t :=
          Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (ih y hy) (hC.nonneg x y)
      _ = (∑ y ∈ S, P x y) * (1 - δ) ^ t := by rw [Finset.sum_mul]
      _ ≤ (1 - δ) * (1 - δ) ^ t :=
          mul_le_mul_of_nonneg_right (hesc x hx) (by positivity)
      _ = (1 - δ) ^ (t + 1) := by ring

lemma pow_le_exp_neg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (t : ℕ) :
    (1 - δ) ^ t ≤ Real.exp (-(t * δ)) := by
  have hb : (1 - δ) ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ); linarith
  induction t with
  | zero => simp
  | succ t ih =>
    calc (1 - δ) ^ (t + 1) = (1 - δ) ^ t * (1 - δ) := by ring
      _ ≤ Real.exp (-(t * δ)) * Real.exp (-δ) :=
          mul_le_mul ih hb (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-((t + 1 : ℕ) * δ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Survival probability from `π` conditioned on `S`, under a uniform escape rate. -/
theorem survival_prob_le (hC : IsChain P π) (S : Finset V) (hS : 0 < ∑ x ∈ S, π x)
    {δ : ℝ} (hesc : EscapeRate P S δ) (t : ℕ) :
    (∑ x ∈ S, π x * stay P S t x) / (∑ x ∈ S, π x) ≤ (1 - δ) ^ t := by
  rw [div_le_iff₀ hS]
  calc ∑ x ∈ S, π x * stay P S t x ≤ ∑ x ∈ S, π x * (1 - δ) ^ t :=
        Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (stay_le_pow hC S hesc t x hx) (hC.pi_nonneg x)
    _ = (1 - δ) ^ t * ∑ x ∈ S, π x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring

/-- **Covering proposal.**  Suppose the kernel dominates, by a factor `r`, a Metropolis
independence sampler with global proposal `q`, and `q` covers the target: `c·π ≤ q ≤ C·π`.  Then
the escape rate from any `S` is at least `r · (c²/C) · π Sᶜ`.  Nothing here depends on the
landscape, so no `exp (n ·)` appears: the whole cost of a global move is the covering ratio. -/
theorem escapeRate_covering (hC : IsChain P π) {q : V → ℝ} {c C r : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hr : 0 ≤ r) (hπ : ∀ x, 0 < π x)
    (hlo : ∀ y, c * π y ≤ q y) (hhi : ∀ y, q y ≤ C * π y)
    (hP : ∀ x y, x ≠ y → r * (q y * min 1 (π y * q x / (π x * q y))) ≤ P x y)
    (S : Finset V) :
    EscapeRate P S (r * (c ^ 2 / C) * ∑ y ∈ Sᶜ, π y) := by
  have hC0 : 0 < C := lt_of_lt_of_le hc hcC
  have hq : ∀ y, 0 < q y := fun y => lt_of_lt_of_le (mul_pos hc (hπ y)) (hlo y)
  refine escapeRate_of_out_ge hC S fun x hx => ?_
  have hpt : ∀ y ∈ Sᶜ, r * (c ^ 2 / C) * π y ≤ P x y := by
    intro y hy
    have hne : x ≠ y := fun h => by
      rw [h] at hx; exact (Finset.mem_compl.1 hy) hx
    have hratio : c / C ≤ π y * q x / (π x * q y) := by
      rw [div_le_div_iff₀ hC0 (mul_pos (hπ x) (hq y))]
      have h1 : c * (π x * q y) ≤ c * (π x * (C * π y)) := by
        calc c * (π x * q y) = (c * π x) * q y := by ring
          _ ≤ (c * π x) * (C * π y) :=
              mul_le_mul_of_nonneg_left (hhi y) (mul_nonneg hc.le (hπ x).le)
          _ = c * (π x * (C * π y)) := by ring
      have h2 : c * (π x * (C * π y)) ≤ π y * q x * C := by
        calc c * (π x * (C * π y)) = (c * π x) * (C * π y) := by ring
          _ ≤ q x * (C * π y) :=
              mul_le_mul_of_nonneg_right (hlo x) (mul_nonneg hC0.le (hπ y).le)
          _ = π y * q x * C := by ring
      linarith
    have hmin : c / C ≤ min 1 (π y * q x / (π x * q y)) :=
      le_min ((div_le_one hC0).2 hcC) hratio
    have hinner : c ^ 2 / C * π y ≤ q y * min 1 (π y * q x / (π x * q y)) := by
      calc c ^ 2 / C * π y = (c * π y) * (c / C) := by ring
        _ ≤ q y * min 1 (π y * q x / (π x * q y)) :=
            mul_le_mul (hlo y) hmin (div_nonneg hc.le hC0.le) (hq y).le
    calc r * (c ^ 2 / C) * π y = r * (c ^ 2 / C * π y) := by ring
      _ ≤ r * (q y * min 1 (π y * q x / (π x * q y))) :=
          mul_le_mul_of_nonneg_left hinner hr
      _ ≤ P x y := hP x y hne
  calc r * (c ^ 2 / C) * ∑ y ∈ Sᶜ, π y
      = ∑ y ∈ Sᶜ, r * (c ^ 2 / C) * π y := by rw [Finset.mul_sum]
    _ ≤ ∑ y ∈ Sᶜ, P x y := Finset.sum_le_sum hpt

/-- **Escape guarantee for a mode-jumping sampler.**  Combining the two previous results: if with
probability `r` the chain proposes from a global distribution covering the target, it leaves any
set `S` geometrically at rate `δ = r · (c²/C) · π Sᶜ`, so it escapes in `O(1/δ)` steps — a bound
with no `exp (n ·)` factor, in contrast with `trapping_local`.

The covering constants are where the difficulty now lives: `C/c²` is the price of an imperfect
global proposal, and for a variational/SBN proposal it is exactly a measure of how well the
approximation covers the posterior. -/
theorem modeJump_escape (hC : IsChain P π) {q : V → ℝ} {c C r : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hr : 0 ≤ r) (hπ : ∀ x, 0 < π x)
    (hlo : ∀ y, c * π y ≤ q y) (hhi : ∀ y, q y ≤ C * π y)
    (hP : ∀ x y, x ≠ y → r * (q y * min 1 (π y * q x / (π x * q y))) ≤ P x y)
    (S : Finset V) (hS : 0 < ∑ x ∈ S, π x) (t : ℕ) :
    (∑ x ∈ S, π x * stay P S t x) / (∑ x ∈ S, π x)
      ≤ (1 - r * (c ^ 2 / C) * ∑ y ∈ Sᶜ, π y) ^ t :=
  survival_prob_le hC S hS
    (escapeRate_covering hC hc hcC hr hπ hlo hhi hP S) t

/-! ### Heat-bath (Gibbs) updates: escape without an acceptance penalty

Two papers bracket this file's subject, and comparing them is instructive.

*Štefankovič and Vigoda* (SIAM J. Discrete Math. **25** (2011) 1194-1211) prove that for
homogeneous data on closely related species the **heat bath SPR** chain has mixing time at most
`50 n`.  *Mossel and Vigoda* (Ann. Appl. Probab. **16** (2006) 2215-2234) prove that for data from
a mixture of two 5-taxon trees the **Metropolis** NNI and SPR chains have mixing time at least
`c exp (c N)` in the number of characters `N`.

The obvious explanation -- branch length -- is not available.  Both assume short branches, and
Štefankovič and Vigoda say so of the whole literature: all of these results require branch lengths
small enough that only the dominant terms of the likelihood matter.  Two differences remain, and no
paper varies one while holding the other fixed: the data (single tree versus mixture) and the
operator (heat bath versus Metropolis, a distinction those authors draw explicitly).

The operator half is expressible here.  Every lower bound above carries a Metropolis acceptance
factor `min 1 (π y / π x)`, and that factor is what collapses in a deep basin.  A heat-bath update
has no such factor: it resamples within an orbit in proportion to `π`, and always moves.  Its
escape rate is a *weight share* rather than a *likelihood ratio*, which is why it survives where
Metropolis does not.  In Štefankovič and Vigoda's setting the share is `≥ 1/(5n)`, giving escape in
`O(n)` steps -- their `50 n`. -/

/-- A partition of the state space into the orbits a heat-bath update resamples within.

For heat bath SPR the orbit of a tree `T` is the set of trees obtained by regrafting one pruned
subtree.  That set is the same for every tree in it, which is what `closed` says, and it is exactly
what makes the update reversible: the normalizer is constant along an orbit. -/
structure Orbits (orb : V → Finset V) : Prop where
  mem_self : ∀ x, x ∈ orb x
  closed : ∀ x y, y ∈ orb x → orb y = orb x

/-- Orbit membership is symmetric. -/
lemma Orbits.symm {orb : V → Finset V} (hO : Orbits orb) {x y : V} (h : y ∈ orb x) :
    x ∈ orb y := by
  rw [hO.closed x y h]; exact hO.mem_self x

/-- The heat-bath (Gibbs) kernel: resample within the orbit in proportion to `π`.  There is no
accept/reject step -- contrast the `min 1 (π y / π x)` in `modeJump_escape`. -/
noncomputable def heatBath (π : V → ℝ) (orb : V → Finset V) : V → V → ℝ :=
  fun x y => if y ∈ orb x then π y / ∑ z ∈ orb x, π z else 0

/-- A heat-bath update is a Markov chain with stationary distribution `π`: it is reversible,
because the orbit normalizer is constant along an orbit. -/
theorem heatBath_isChain {orb : V → Finset V} (hO : Orbits orb) (hπ : ∀ x, 0 ≤ π x)
    (hZ : ∀ x, 0 < ∑ z ∈ orb x, π z) : IsChain (heatBath π orb) π where
  nonneg x y := by
    unfold heatBath; split
    · exact div_nonneg (hπ y) (hZ x).le
    · exact le_rfl
  row x := by
    have hfil : (Finset.univ.filter (fun y => y ∈ orb x)) = orb x := by ext y; simp
    unfold heatBath
    rw [← Finset.sum_filter, hfil, ← Finset.sum_div, div_self (ne_of_gt (hZ x))]
  pi_nonneg := hπ
  stat y := by
    have hfil : (Finset.univ.filter (fun x => y ∈ orb x)) = orb y := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hO.symm h, fun h => hO.symm h⟩
    have hre : ∀ x, π x * (if y ∈ orb x then π y / ∑ z ∈ orb x, π z else 0)
        = if y ∈ orb x then π x * π y / ∑ z ∈ orb x, π z else 0 := by
      intro x; split <;> simp [mul_div_assoc]
    unfold heatBath
    simp only [hre]
    rw [← Finset.sum_filter, hfil]
    have hzz : ∀ x ∈ orb y, (∑ z ∈ orb x, π z) = ∑ z ∈ orb y, π z :=
      fun x hx => by rw [hO.closed y x hx]
    have hne : (∑ z ∈ orb y, π z) ≠ 0 := ne_of_gt (hZ y)
    rw [Finset.sum_congr rfl (fun x hx => by rw [hzz x hx]), ← Finset.sum_div, ← Finset.sum_mul,
      mul_comm, mul_div_assoc, div_self hne, mul_one]

/-- **Heat-bath escape carries no acceptance penalty.**  The one-step escape probability from `S`
is the share of `π`-weight that `Sᶜ` holds inside the current orbit.  No likelihood ratio appears,
so a deep basin does not suppress it: what matters is only how much posterior mass lies outside
`S` within reach of one resampling. -/
theorem escapeRate_heatBath {orb : V → Finset V} (hO : Orbits orb) (hπ : ∀ x, 0 ≤ π x)
    (hZ : ∀ x, 0 < ∑ z ∈ orb x, π z) (S : Finset V) {δ : ℝ}
    (hδ : ∀ x ∈ S, δ * (∑ z ∈ orb x, π z) ≤ ∑ y ∈ orb x \ S, π y) :
    EscapeRate (heatBath π orb) S δ := by
  refine escapeRate_of_out_ge (heatBath_isChain hO hπ hZ) S ?_
  intro x hx
  have hfil : (Sᶜ.filter (fun y => y ∈ orb x)) = orb x \ S := by
    ext y; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff]; tauto
  show δ ≤ ∑ y ∈ Sᶜ, heatBath π orb x y
  unfold heatBath
  rw [← Finset.sum_filter, hfil, ← Finset.sum_div, le_div_iff₀ (hZ x)]
  exact hδ x hx

/-- **Geometric escape for a heat-bath chain.**  With an orbit weight share of at least `δ`, the
chain has left `S` within `O(1/δ)` steps.  At `δ = 1/(5n)`, the share Štefankovič and Vigoda
establish for heat bath SPR on homogeneous short-branch data, this is `O(n)` steps. -/
theorem heatBath_stay_le {orb : V → Finset V} (hO : Orbits orb) (hπ : ∀ x, 0 ≤ π x)
    (hZ : ∀ x, 0 < ∑ z ∈ orb x, π z) (S : Finset V) {δ : ℝ}
    (hδ : ∀ x ∈ S, δ * (∑ z ∈ orb x, π z) ≤ ∑ y ∈ orb x \ S, π y) :
    ∀ t, ∀ x ∈ S, stay (heatBath π orb) S t x ≤ (1 - δ) ^ t :=
  stay_le_pow (heatBath_isChain hO hπ hZ) S (escapeRate_heatBath hO hπ hZ S hδ)

/-! ### Drift: the engine of Štefankovič and Vigoda's bound

Štefankovič and Vigoda's Theorem 1.1 (`T_mix ≤ 50n` for heat bath SPR on homogeneous short-branch
data) is proved in three stages.  First, the leading term of the maximum log-likelihood is a
weighted parsimony score `A T = ∑_{e ∈ E(T*)} α*_e · cut_{R(T*,e)} T` -- that is their Lemma 2.1,
an asymptotic expansion in the branch-length scale `ε`, and it is not formalized here.  Second, a
combinatorial argument that SPR moves greedily reduce that score.  Third, a short probabilistic
step: a quantity bounded by `n` falls by at least one with probability at least `1/(5n)` per step,
so the optimum is reached in expected time `O(n)`, and Markov's inequality turns that into "reached
within `50n` steps with probability `9/10`".

That third stage is what this section formalizes, in the general form it deserves.  Mathlib has no
Foster-Lyapunov or drift theorem, so it is built here from the sub-stochastic `stay` kernel already
in this file.

Three ways in which this is more than a transcription.

* **It does not need the potential to be monotone.**  Their combinatorial lemmas have to rule out
  moves that increase the score (their Lemma 7 bounds `A T'` from below when the number of bad
  edges goes up).  `Drift` asks only that the potential fall *in expectation*, so increases are
  allowed as long as they are paid for.
* **It does not mention the operator.**  Their `50n` is for heat bath SPR.  Nothing below refers to
  heat bath, SPR, or indeed to trees: any chain admitting a potential with the drift property gets
  the same conclusion, Metropolis NNI, SPR and TBR included.  The mechanism is potential descent,
  not the move set.
* **It runs backwards too.**  `drift_rate_le_of_trapped` turns a certified bottleneck -- the
  subject of the rest of this file -- into an upper bound on the drift rate that *any* Lyapunov
  function can achieve.  So the barrier bounds here and the fast-mixing bounds there are two views
  of one quantity, and a certified barrier rules out a Štefankovič-Vigoda-style proof in that
  region. -/

/-- `stay` is non-increasing in the number of steps. -/
lemma stay_antitone (hC : IsChain P π) (S : Finset V) :
    ∀ t x, stay P S (t + 1) x ≤ stay P S t x := by
  intro t
  induction t with
  | zero =>
    intro x
    have h1 : stay P S 1 x = ∑ y ∈ S, P x y := by simp [stay]
    have h0 : stay P S 0 x = 1 := rfl
    rw [h1, h0]
    calc ∑ y ∈ S, P x y ≤ ∑ y, P x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun y _ _ => hC.nonneg x y)
      _ = 1 := hC.row x
  | succ t ih =>
    intro x
    show ∑ y ∈ S, P x y * stay P S (t + 1) y ≤ ∑ y ∈ S, P x y * stay P S t y
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hC.nonneg x y)

/-- Monotone form of `stay_antitone`. -/
lemma stay_le_of_le (hC : IsChain P π) (S : Finset V) {t u : ℕ} (h : t ≤ u) (x : V) :
    stay P S u x ≤ stay P S t x := by
  induction u with
  | zero => rw [Nat.le_zero.1 h]
  | succ u ih =>
    rcases Nat.lt_or_ge t (u + 1) with hlt | hge
    · exact (stay_antitone hC S u x).trans (ih (Nat.lt_succ_iff.1 hlt))
    · rw [Nat.le_antisymm h hge]

/-- **Drift towards the optimum.**  The potential `Φ` falls by at least `p` in one step, in
expectation, counting a step that leaves `S` as having reached potential `0`.

`S` is the set of states still to be improved and `Φ x` measures how far `x` has to go; for
Štefankovič and Vigoda, `S` is the set of trees other than the generating one and `Φ` counts bad
edges. -/
def Drift (P : V → V → ℝ) (S : Finset V) (Φ : V → ℝ) (p : ℝ) : Prop :=
  ∀ x ∈ S, (∑ y ∈ S, P x y * Φ y) + p ≤ Φ x

/-- **Expected time to leave `S` is at most `Φ x / p`.**  Stated without division: the total time
the chain spends in `S`, summed over any horizon, satisfies `p · (time) ≤ Φ x`.

This is the drift conclusion, and the reason their expected hitting time is `O(n)`: a potential
bounded by `n` falling at rate `1/(5n)` gives `5n²`, and their sharper combinatorial accounting
gives `O(n)`. -/
theorem sum_stay_le_of_drift (hC : IsChain P π) (S : Finset V) {Φ : V → ℝ} {p : ℝ}
    (hΦ : ∀ y, 0 ≤ Φ y) (hd : Drift P S Φ p) :
    ∀ (T : ℕ), ∀ x ∈ S, p * ∑ t ∈ Finset.range T, stay P S t x ≤ Φ x := by
  intro T
  induction T with
  | zero => intro x _; simpa using hΦ x
  | succ T ih =>
    intro x hx
    have hrec : ∑ t ∈ Finset.range (T + 1), stay P S t x
        = (∑ y ∈ S, P x y * ∑ t ∈ Finset.range T, stay P S t y) + 1 := by
      rw [Finset.sum_range_succ']
      have hswap : ∑ t ∈ Finset.range T, stay P S (t + 1) x
          = ∑ y ∈ S, P x y * ∑ t ∈ Finset.range T, stay P S t y := by
        show ∑ t ∈ Finset.range T, (∑ y ∈ S, P x y * stay P S t y) = _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      rw [hswap]
      rfl
    rw [hrec, mul_add, mul_one]
    have hb : p * (∑ y ∈ S, P x y * ∑ t ∈ Finset.range T, stay P S t y)
        ≤ ∑ y ∈ S, P x y * Φ y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      calc p * (P x y * ∑ t ∈ Finset.range T, stay P S t y)
          = P x y * (p * ∑ t ∈ Finset.range T, stay P S t y) := by ring
        _ ≤ P x y * Φ y := mul_le_mul_of_nonneg_left (ih y hy) (hC.nonneg x y)
    linarith [hd x hx]

/-- **Markov's inequality step.**  After `T` steps the chain is still in `S` with probability at
most `Φ x / (p T)`.  Stated without division as `T · p · stay ≤ Φ x`.

With `Φ ≤ n` and `p = 1/(5n)` this is Štefankovič and Vigoda's `9/10` at `T = 50n`. -/
theorem stay_le_of_drift (hC : IsChain P π) (S : Finset V) {Φ : V → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (hΦ : ∀ y, 0 ≤ Φ y) (hd : Drift P S Φ p) (T : ℕ) (x : V) (hx : x ∈ S) :
    (T : ℝ) * p * stay P S T x ≤ Φ x := by
  have hsum : (T : ℝ) * stay P S T x ≤ ∑ t ∈ Finset.range T, stay P S t x := by
    have := Finset.card_nsmul_le_sum (Finset.range T) (fun t => stay P S t x)
      (stay P S T x) (fun t ht => stay_le_of_le hC S (Nat.le_of_lt_succ
        (Nat.lt_succ_of_lt (Finset.mem_range.1 ht))) x)
    simpa [Finset.card_range, nsmul_eq_mul] using this
  have hmul : p * ((T : ℝ) * stay P S T x) ≤ p * ∑ t ∈ Finset.range T, stay P S t x :=
    mul_le_mul_of_nonneg_left hsum hp
  have := sum_stay_le_of_drift hC S hΦ hd T x hx
  nlinarith [hmul, this]

/-- **A certified bottleneck caps the drift rate.**  The converse reading: if the chain is still in
`S` with probability at least `c` after `T` steps -- which is what every bound in the rest of this
file certifies -- then no potential can satisfy the drift property at a rate better than
`Φ x / (c T)`.

So a barrier does not merely fail to be covered by a Štefankovič-Vigoda-style argument; it rules
such an argument out, because the Lyapunov function it would need cannot exist. -/
theorem drift_rate_le_of_trapped (hC : IsChain P π) (S : Finset V) {Φ : V → ℝ} {p c : ℝ}
    (hp : 0 ≤ p) (hΦ : ∀ y, 0 ≤ Φ y) (hd : Drift P S Φ p) (T : ℕ) {x : V} (hx : x ∈ S)
    (htrap : c ≤ stay P S T x) :
    (T : ℝ) * p * c ≤ Φ x := by
  have hmain := stay_le_of_drift hC S hp hΦ hd T x hx
  have hTp : 0 ≤ (T : ℝ) * p := mul_nonneg (Nat.cast_nonneg T) hp
  nlinarith [mul_le_mul_of_nonneg_left htrap hTp]

/-! ### Foster-Lyapunov

`Drift` above is stated for the *killed* chain: the sum runs over `S`, so mass that leaves `S` is
counted as having reached potential `0`.  That is the form the induction wants, but it is not how
the drift condition is usually written.  The textbook Foster-Lyapunov condition sums over the whole
space and allows the potential to rise on an exceptional set `C`:

`(P W) x ≤ W x - f x + b · 1_C x`.

`FosterLyapunov.drift` shows the textbook form implies the killed form, so Foster's criterion for
hitting times follows from `sum_stay_le_of_drift` with no further work.  Mathlib has neither
condition. -/

/-- **The Foster-Lyapunov drift condition**, in textbook form: one step of `P` decreases the
potential `W` by at least `f x`, except on `C`, where it may rise by `b`. -/
def FosterLyapunov (P : V → V → ℝ) (W : V → ℝ) (f : V → ℝ) (C : Finset V) (b : ℝ) : Prop :=
  ∀ x, (∑ y, P x y * W y) ≤ W x - f x + (if x ∈ C then b else 0)

/-- The textbook condition implies the killed condition `Drift` uses, off the exceptional set.
Mass leaving `Cᶜ` has reached `C`, and dropping it only lowers the sum. -/
theorem FosterLyapunov.drift [DecidableEq V] {W : V → ℝ} {C : Finset V} {b p : ℝ}
    (hW : ∀ y, 0 ≤ W y) (hP : ∀ x y, 0 ≤ P x y)
    (hFL : FosterLyapunov P W (fun _ => p) C b) :
    Drift P Cᶜ W p := by
  intro x hx
  have hxC : x ∉ C := by simpa using hx
  have hsub : (∑ y ∈ Cᶜ, P x y * W y) ≤ ∑ y, P x y * W y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => mul_nonneg (hP x y) (hW y))
  have h := hFL x
  rw [if_neg hxC] at h
  linarith

/-- **Foster's criterion for hitting times.**  Under the textbook drift condition with constant
rate `p`, the expected time to reach `C` from `x` is at most `W x / p`. -/
theorem sum_stay_le_of_fosterLyapunov [DecidableEq V] (hC : IsChain P π) {W : V → ℝ}
    {C : Finset V} {b p : ℝ} (hW : ∀ y, 0 ≤ W y)
    (hFL : FosterLyapunov P W (fun _ => p) C b) :
    ∀ (T : ℕ), ∀ x ∈ Cᶜ, p * ∑ t ∈ Finset.range T, stay P Cᶜ t x ≤ W x :=
  sum_stay_le_of_drift hC Cᶜ hW (FosterLyapunov.drift hW hC.nonneg hFL)

/-- **Geometric drift**: the potential contracts by a factor `lam` per step inside `S`, rather than
falling by a fixed amount.  This is the hypothesis behind geometric ergodicity. -/
def GeomDrift (P : V → V → ℝ) (S : Finset V) (W : V → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ S, (∑ y ∈ S, P x y * W y) ≤ lam * W x

/-- **Geometric drift gives exponential escape**, `stay ≤ lam^t · W x`, as against the `Φ x / (p T)`
of `stay_le_of_drift`.

This strictly generalizes `stay_le_pow`, which is the case `W ≡ 1`, `lam = 1 - δ`: there the
potential carries no information and the contraction is the uniform escape rate.  A genuine
potential buys an exponential rate where only a polynomial one was available. -/
theorem stay_le_pow_of_geomDrift (hC : IsChain P π) (S : Finset V) {W : V → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hW : ∀ y ∈ S, 1 ≤ W y) (hgd : GeomDrift P S W lam) :
    ∀ (t : ℕ), ∀ x ∈ S, stay P S t x ≤ lam ^ t * W x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    show (1:ℝ) ≤ lam ^ 0 * W x
    simpa using hW x hx
  | succ t ih =>
    intro x hx
    show ∑ y ∈ S, P x y * stay P S t y ≤ lam ^ (t + 1) * W x
    calc ∑ y ∈ S, P x y * stay P S t y
        ≤ ∑ y ∈ S, P x y * (lam ^ t * W y) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih y hy) (hC.nonneg x y)
      _ = lam ^ t * ∑ y ∈ S, P x y * W y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ lam ^ t * (lam * W x) := mul_le_mul_of_nonneg_left (hgd x hx) (pow_nonneg hlam t)
      _ = lam ^ (t + 1) * W x := by ring

/-! ### From a greedy descent to a drift

Štefankovič and Vigoda's combinatorial contribution is that from any tree other than the generating
one, *some* SPR move strictly reduces the parsimony score.  That is a statement about the move
graph, with no probability in it.  `drift_of_hasDescent` converts such a statement into a `Drift`,
which is the step their section 2.4 performs by hand, and which `sum_stay_le_of_drift` then turns
into a hitting-time bound.

What remains unformalized is their Lemma 2.1 -- that the leading term of the maximum log-likelihood
is the parsimony score -- which is an asymptotic expansion in the branch-length scale, and the
combinatorial fact itself for SPR on trees.  Everything downstream of those two is here. -/

/-- Every state of `S` has a neighbour that improves the potential by at least `d`. -/
def HasDescent (nbhd : V → Finset V) (W : V → ℝ) (S : Finset V) (d : ℝ) : Prop :=
  ∀ x ∈ S, ∃ y ∈ nbhd x, W y + d ≤ W x

/-- **A greedy descent in the move graph is a drift.**  If every state of `S` has a neighbour
improving the potential by `d`, the kernel gives each neighbour mass at least `q`, and no move the
kernel can make increases the potential, then the chain drifts at rate `q · d`. -/
theorem drift_of_hasDescent (hC : IsChain P π) (S : Finset V)
    {nbhd : V → Finset V} {W : V → ℝ} {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hWnn : ∀ y, 0 ≤ W y) (hdesc : HasDescent nbhd W S d)
    (hmass : ∀ x ∈ S, ∀ y ∈ nbhd x, q ≤ P x y)
    (hmono : ∀ x ∈ S, ∀ y, 0 < P x y → W y ≤ W x) :
    Drift P S W (q * d) := by
  intro x hx
  obtain ⟨z, hzn, hz⟩ := hdesc x hx
  have hqz : q ≤ P x z := hmass x hx z hzn
  have hWx : 0 ≤ W x := hWnn x
  have hPz : 0 ≤ P x z := hC.nonneg x z
  have hsumS : ∑ y ∈ S, P x y ≤ 1 := by
    calc ∑ y ∈ S, P x y ≤ ∑ y, P x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun y _ _ => hC.nonneg x y)
      _ = 1 := hC.row x
  -- every term is bounded by `P x y * W x`, since no reachable move raises the potential
  have hterm : ∀ y ∈ S, P x y * W y ≤ P x y * W x := by
    intro y _
    rcases eq_or_lt_of_le (hC.nonneg x y) with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (hmono x hx y hpos) (hC.nonneg x y)
  by_cases hzS : z ∈ S
  · -- the improving neighbour is itself in `S`: split it off
    have hsplit : (∑ y ∈ S.erase z, P x y * W y) + P x z * W z = ∑ y ∈ S, P x y * W y :=
      Finset.sum_erase_add S _ hzS
    have hcard : (∑ y ∈ S.erase z, P x y) + P x z = ∑ y ∈ S, P x y :=
      Finset.sum_erase_add S _ hzS
    have h1 : ∑ y ∈ S.erase z, P x y * W y ≤ (∑ y ∈ S.erase z, P x y) * W x := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y hy => hterm y (Finset.mem_of_mem_erase hy)
    have h2 : P x z * W z ≤ P x z * (W x - d) :=
      mul_le_mul_of_nonneg_left (by linarith) hPz
    have hrest : 0 ≤ ∑ y ∈ S.erase z, P x y :=
      Finset.sum_nonneg fun y _ => hC.nonneg x y
    nlinarith [hsplit, hcard, h1, h2, hsumS, hqz, hWx, hd, hrest]
  · -- the improving neighbour has already left `S`, which only helps
    have hdW : d ≤ W x := by linarith [hWnn z]
    have hbound : ∑ y ∈ S, P x y * W y ≤ (∑ y ∈ S, P x y) * W x := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y hy => hterm y hy
    have hmiss : (∑ y ∈ S, P x y) + P x z ≤ 1 := by
      have hins : insert z S ⊆ Finset.univ := Finset.subset_univ _
      have : (∑ y ∈ insert z S, P x y) ≤ ∑ y, P x y :=
        Finset.sum_le_sum_of_subset_of_nonneg hins (fun y _ _ => hC.nonneg x y)
      rw [Finset.sum_insert hzS, hC.row x] at this
      linarith
    nlinarith [hbound, hmiss, hqz, hWx, hd, hdW]

end MCMC

end ShaliziPhylo
