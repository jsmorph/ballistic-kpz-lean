module

public import KPZ.Response.ShellBudget

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

def Replace (g : Descent) (d : ComparisonData) (n : ℕ) (S : Set ℝ) (y : Input)
    (r : ℝ≥0) (B M ε δ : ℝ) :=
  ∀ ⦃a b i w⦄, Strip g d n S y r B M a b i w → ∀ ⦃u v⦄,
    Wide S r u v → |(v-u)-(b-a)| ≤ δ*r →
    ∀ ⦃x z⦄, NearZero r B x → NearZero r B z →
    |((z:ℝ)-x)-((endpoint i w:ℝ)-i)| ≤ δ*spatialWidth r →
    ∃ t, Segment (read y u v) x t ∧ endpoint x t = z ∧
      earned a b w - ε/2*beta r ≤ earned u v t

variable {g : Descent} {d : ComparisonData} {n : ℕ} {r : ℝ≥0}
    {a b B M ε δ : ℝ} {S T : Set ℝ} {y : Input} {i : ℤ} {w : List Move}

theorem replace (g : Descent) (d : ComparisonData) (hB : 0 ≤ B) (M : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ g.low (n+1)/4 ∧
      ∀ᶠ r : ℝ≥0 in atTop, ∀ {S y}, Test d S y r → Replace g d (n+1) S y r B M ε δ := by
  obtain ⟨F,hF,h⟩ := shift_cost
  obtain ⟨n,δ,hs⟩ := small g d hB M F he
  let m := n+1
  let C := d.budget B*(2*g.high m)^d.γ
  have hl := g.low_pos m
  have hu := g.high_pos m
  refine ⟨n,δ,hs.pos,hs.low,?_⟩
  filter_upwards [angle_le (2*B) (show 0 < g.low m/8 by positivity),
    beta_le C (show 0 < g.low m/4 by positivity),duration_ge (mul_pos two_pos hu),
    Range.estimates.window.angle_small 1 (by norm_num : (0:ℝ) < 1/2)]
    with r h₀ h₁ h₂ h₃ S y hy a b i w hw u v hv ht x z hx hz h₄
  rw [one_mul] at h₃
  change Strip g d m S y r B M a b i w at hw
  have h₅ : δ*r ≤ (b-a)/4 := by
    linarith only [hw.length_ge,mul_le_mul_of_nonneg_right
      (show δ ≤ g.low m/4 from hs.low) r.coe_nonneg]
  have h₆ : (b-a)/2 ≤ v-u := by linarith only [h₅,(abs_le.mp ht).1,hw.time]
  have h₇ : v-u ≤ 2*g.high m*r := by
    linarith only [hw.length_le,(abs_le.mp ht).2,mul_le_mul_of_nonneg_right
      (show δ ≤ g.high m from hs.high) r.coe_nonneg]
  have hp := (mul_pos hl (NNReal.coe_pos.mpr hy.positive)).trans_le hw.length_ge
  have h₈ := h hy.positive h₃ hp h₆ hs.pos h₅ h₄
  have h₉ := h₈.trans (add_le_add (mul_le_mul_of_nonneg_left
    hw.bound hF.le) le_rfl)
  have h₁₀ := sites_difference hx hz
  obtain ⟨t,ht,ht',h₁₁⟩ := (hy.bounds hB).upper hv (by linarith only [hp,h₆]) hx hz
    (mul_pos two_pos hu) h₂ h₇ (by linarith only [h₀,h₆,h₁₀,hw.length_ge])
    (show C*beta r ≤ (v-u)/2 by linarith only [h₁,h₆,hw.length_ge])
  have h₁₂ := (hy.bounds hB).earned_le hw.toWide hw.path hw.boxed (mul_pos two_pos hu)
    h₂ (by linarith only [hw.length_le,hp])
  have h₁₃ := mul_le_mul_of_nonneg_right d.small
    (cone_half.bill_nonneg (sub_nonneg.mpr hv.time) ((z:ℝ)-x))
  have h₁₄ := mul_le_mul_of_nonneg_right (show C ≤ ε/8 from hs.error) (beta_pos r).le
  have h₁₅ := mul_le_mul_of_nonneg_right (show 2*(F*(M*g.rate d^m)+δ) ≤ ε/4
    from hs.loss) (beta_pos r).le
  unfold C at h₁₄
  exact ⟨t,ht,ht',by linarith only [h₉,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅]⟩

end Shell

end Coordinates

end Response

end
end KPZ
