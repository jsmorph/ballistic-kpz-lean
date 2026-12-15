module

public import KPZ.Calibration.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

/-- A comparable scale with a strict increase at every doubling.
The infimum takes the best power lower estimate from all larger times. -/
theorem excursion_scale (hg : BetaGrowth) :
    ∃ (f : ℝ≥0 → ℝ) (a δ : ℝ), 0 < a ∧ 0 < δ ∧ ∀ t : ℝ≥0, 1 ≤ t →
      a ≤ f t ∧ f t ≤ 1 ∧ (1+2*δ)*(f t * beta t) ≤ f (t+t) * beta (t+t) := by
  obtain ⟨a,η,ha,hη,hg⟩ := hg
  let S (t : ℝ≥0) := {u : ℝ | ∃ s : ℝ≥0, t ≤ s ∧ u = beta s * ((t:ℝ)/s)^η}
  let f (t : ℝ≥0) := sInf (S t) / beta t
  have hmem (t : ℝ≥0) (ht : 1 ≤ t) : beta t ∈ S t := by
    have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
    exact ⟨t,le_rfl,by rw [div_self ht'.ne',one_rpow,mul_one]⟩
  have hlow (t : ℝ≥0) (ht : 1 ≤ t) : a * beta t ∈ lowerBounds (S t) := by
    rintro _ ⟨s,hs,rfl⟩
    have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
    have hs' := NNReal.coe_pos.mpr (zero_lt_one.trans_le (ht.trans hs))
    have h := (le_div_iff₀ (beta_pos _)).mp (hg t s ht hs)
    have hd := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((t:ℝ)/s)^η)
    apply le_trans _ hd
    have hi : ((s:ℝ)/t)^η * ((t:ℝ)/s)^η = 1 := by
      rw [← mul_rpow (by positivity) (by positivity),div_mul_div_cancel₀ ht'.ne',
        div_self hs'.ne',one_rpow]
    linear_combination -(a*beta t)*hi
  let δ := ((2:ℝ)^η-1)/2
  have hd : 0 < δ :=
    half_pos (sub_pos.mpr (one_lt_rpow (by norm_num) hη))
  refine ⟨f,a,δ,ha,hd,?_⟩
  intro t ht
  have hT := ht.trans (le_add_of_nonneg_right (show 0 ≤ t from t.coe_nonneg))
  have hb : BddBelow (S t) := ⟨_,hlow t ht⟩
  have h₁ := hmem t ht
  refine ⟨(le_div_iff₀ (beta_pos _)).mpr (le_csInf ⟨_,h₁⟩ (hlow t ht)),?_,?_⟩
  · exact (div_le_one (beta_pos _)).mpr (csInf_le hb h₁)
  · unfold f
    rw [div_mul_cancel₀ _ (beta_pos t).ne',div_mul_cancel₀ _ (beta_pos (t+t)).ne',
      show 1+2*δ = (2:ℝ)^η by unfold δ; ring]
    apply le_csInf ⟨_,hmem _ hT⟩
    rintro _ ⟨s,hs,rfl⟩
    have hts := (le_add_of_nonneg_right t.coe_nonneg).trans hs
    have hh : beta s * ((t:ℝ)/s)^η ∈ S t := ⟨s,hts,rfl⟩
    rw [NNReal.coe_add,← two_mul,mul_div_assoc,mul_rpow (by norm_num) (by positivity),
      mul_left_comm (beta s)]
    exact mul_le_mul_of_nonneg_left (csInf_le hb hh) (by positivity)

end Response

end
end KPZ
