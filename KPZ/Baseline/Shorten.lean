module

public import KPZ.Avoidance.Decay

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance

variable {S : Set ℝ} {T d u a b q m : ℝ} {x : ℤ} {ρ : Timeline}

theorem shorten (h : Bounds S T m q ρ) (hq : Cone q)
    (hs : Avoids S T a b (T-u) ρ) (hu : u ∈ S) (hd : d ∈ S)
    (hu₀ : 0 < u) (hud : u < d) (hdT : d ≤ T)
    (hm : m ≤ d-u) (hgap : b*(T-u) ≤ q*(d-u)) (hx : |(x:ℝ)| ≤ a*T) :
    score0 0 x (ρ (0,T)) - score0 0 x (ρ (0,d)) ≤
      margin q*(T-d) + 2*(T-u)^(2/3:ℝ) := by
  by_cases hw : reaches false (ρ (0,T)) 0 x
  · have hut := hud.trans_le hdT
    obtain ⟨y,h₁,h₂,he⟩ := h.coherent.split h.grid.zero hu h.grid.last hu₀.le hut.le hw
    have hr := Route.strict hu₀ h₁
    have hh := Route.wait h.coherent h.grid.last h.grid.last le_rfl x
    have hp : Portion S 0 T u T 0 x y x 0 ρ :=
      ⟨hu,h.grid.last,hut,hr,h₂,hh,by linarith only [he,(hh.at_equal rfl).2]⟩
    have hy := (hs hx hp le_rfl).trans hgap
    obtain ⟨hc,hc'⟩ := h.upper hu hd hdT hr hw hm hy
    obtain ⟨p,hp',hp''⟩ := hq.bill_line (sub_pos.mpr hud) ((x:ℝ)-y)
    rw [hp''] at hc'
    have hl := h.lower hu h.grid.last le_rfl hr (.strict hut h₂) (T-u)
      (by linarith) le_rfl p hp'
    have ho := (h.coherent.combine h.grid.zero hu hd hu₀.le hud.le h₁ hc).2
    have hg := mul_le_mul_of_nonneg_right (dual_le hp') (sub_nonneg.mpr hdT)
    have hd' := hu₀.le.trans hud.le
    have hT := hd'.trans hdT
    have hi : passage 0 d 0 x ρ - passage 0 T 0 x ρ ≤
        (margin q-speed)*(T-d) + 2*(T-u)^(2/3:ℝ) := by
      linarith only [ho,he,hl,hg,hc',rpow_le_rpow (sub_nonneg.mpr hud.le)
        (sub_le_sub hdT (le_refl u)) (by norm_num : (0:ℝ) ≤ 2/3)]
    rw [passage,passage,Q0,Q0,span hd',span hT] at hi
    linarith only [hi]
  change ¬ passageScore 0 x (ρ (0,T)) ≠ ⊥ at hw
  rw [show score0 0 x (ρ (0,T)) = 0 by simp [score0,not_not.mp hw]]
  have h₁ := zero_le_one.trans (margin_ge hq)
  have h₂ := sub_nonneg.mpr hdT
  have h₃ := sub_nonneg.mpr (hud.le.trans hdT)
  exact (sub_nonpos.mpr (score0_nonneg _ _ _)).trans (by positivity)

end
end KPZ.Baseline
