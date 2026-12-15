module

public import KPZ.SharpMean.Split

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

/-- A range on which the simultaneous centered tail applies and costs
at most the stated power of the range. -/
structure Within (t : ℝ≥0) (z : ℤ) (D : ℝ) : Prop where
  speed : |(z:ℝ)| ≤ t/2
  site : |(z:ℝ)| ≤ D*spatialWidth t
  mean : 1+B t z/beta t ≤ D

def Fits (t : ℝ≥0) (K L c : ℝ) :=
  ∀ D : ℝ, 1 ≤ D → K*D*beta t < c*t → ∀ z : ℤ,
    bill (1/2) t z ≤ K*D*beta t → Within t z (L*D)

theorem fits (hK : 1 ≤ K) :
    ∃ L c : ℝ, 1 ≤ L ∧ 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop, Fits t K L c := by
  have ha := angular_contraction
  have hc := Centered.tail
  have hw := Range.estimates.window
  have hm := near_mean ha hc beta_growth
  obtain ⟨A,v,hA,hv,hv',hu⟩ := (bridge_comparison ha hc).local_upper ha hc hm hw
    (by norm_num : (0:ℝ) < 1/4) le_rfl
  let L := 1+(1+1/4)*K+A
  have hL : 1 ≤ L := by unfold L; linarith
  have hv₀ : v ≤ 1/2 := by linarith
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  refine ⟨L,loss v,hL,hw.loss_pos hv (hv₀.trans (by norm_num)),?_⟩
  filter_upwards [hu,mean_linear (show v < 1 by linarith),eventually_gt_atTop 0]
    with t hu hl ht D hD hd z hz
  have ht' := NNReal.coe_pos.mpr ht
  have h₁ : |(z:ℝ)/t| ≤ v := by
    by_contra! he
    have h₂ := hq.monotone (by rw [abs_of_pos hv]; exact he.le : |v| ≤ |(z:ℝ)/t|)
    rw [inside (by rw [abs_of_pos hv]; exact hv₀ : |v| ≤ 1/2)] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ ht'.le
    rw [mul_comm] at h₃
    exact (hz.trans_lt hd).not_ge h₃
  have h₂ : |(z:ℝ)| ≤ v*t := by rwa [abs_div,abs_of_pos ht',div_le_iff₀ ht'] at h₁
  rw [bill_inside (h₁.trans hv₀)] at hz
  have h₃ := hu z h₁
  rw [shapeCost,Int.cast_zero,sub_zero] at h₃
  have hb := beta_pos t
  have h₄ : 1+B t z/beta t ≤ L*D := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hb]
    unfold L
    linarith only [hz,h₃,le_mul_of_one_le_left hb.le hD,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb.le hD) hA.le]
  refine ⟨by linarith only [h₂,mul_le_mul_of_nonneg_right hv₀ ht'.le],?_,h₄⟩
  rw [← div_le_iff₀ (spatialWidth_pos ht)]
  linarith only [hl z h₂,h₄]

end
end KPZ.SharpMean
