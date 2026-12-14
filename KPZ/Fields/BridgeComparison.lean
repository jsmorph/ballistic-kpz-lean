module

public import KPZ.Fields.BridgeDecay

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

/-- The same bridge duration and price apply at every split between the initial
scale and the limiting shape. -/
def BridgeComparison : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/16 →
  ∃ C D κ ρ : ℝ, 0 < C ∧ 0 < D ∧ 0 < κ ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧
    ∀ᶠ t : ℝ≥0 in atTop, ∀ s : ℝ≥0, 0 < s → 4*s ≤ t →
      ∀ A : ℝ, 0 ≤ A → Bridges s A → ∀ x : ℤ, |(x : ℝ)| ≤ ρ*t/2 →
        (1-τ)*B t x ≤ t * loss (|(x : ℝ)| / ((t : ℝ)-2*s)) +
          D*(A + C * beta t * ((t : ℝ)/s)^κ)

theorem bridge_comparison (ha : AngularContraction) (hc : CenteredTail) :
    BridgeComparison := by
  intro τ hτ hτ'
  obtain ⟨κ,r,hκ,hr,hr',hd⟩ := bridge_decay ha
  obtain ⟨C,P,ρ,hC,hP,hρ,hρ',h⟩ := bridge_step ha hc hκ
  obtain ⟨D,hD,hi⟩ := relative_iteration (by linarith : 0 < r) hr' hP hτ hτ'
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨2*C,D,κ,ρ,by positivity,hD,hκ,hρ,hρ',?_⟩
  filter_upwards [hd,eventually_ge_atTop (2*T)]
    with t hd ht s hs hst A hA hb x hx
  let a := fun n => B (bridgeTime s t n) (bridgeSpace x n) / 2^n
  let U := beta t * ((t : ℝ)/s)^κ
  have hU : 0 ≤ A+2*C*U := by have := beta_pos t; unfold U; positivity
  have ha₀ : a 0 = B t x := by simp [a,bridge_time_zero hst,bridgeSpace,B_abs]
  have h₁ (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/16) :
      (1-ε)*a n ≤ a (n+1) + (A+2*C*U)*r^n/ε^P := by
    have hL := (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ≥0) < 2)).mp
      (ht.trans (panel_time_ge hst n))
    have hh := hT _ hL s hs (hst.trans (bridge_time_ge hst n)) A hA hb
      (bridgeSpace x n) (bridge_space_nonneg x n) (bridge_cone hs hst hρ hx n) ε hε hε'
    have he := hd s hs hst n
    rw [mul_assoc (2 : ℝ) (beta t)] at he
    rw [mul_assoc C] at hh
    have h₂ := normalize_bridge hC hA hr hP hε hε' hh he
    unfold a U
    rw [bridge_time_succ,bridge_space_succ]
    exact h₂
  have h₂ := hi a (A+2*C*U) (by rw [ha₀]; exact B_nonneg _ _) hU h₁
  rw [← sub_le_iff_le_add]
  apply bridge_shape hs hst hρ hρ' hx
  intro n
  have hh := h₂ n
  rw [ha₀] at hh
  unfold U a at hh
  linarith only [hh]

end
end KPZ.Fields
