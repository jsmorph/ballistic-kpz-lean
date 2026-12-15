module

public import KPZ.RealMotion.ScaledMotion
public import KPZ.Response.Unfavorable.Interpolated
public import KPZ.Fields.Scales

@[expose] public section

namespace KPZ.EnvelopeMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion
open RealMotion Fields.Contact

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ K : ℝ} {T L : ℝ≥0}

def Comparable (α : ℝ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i)

theorem Comparable.uniform (hc : Comparable α) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, 1 ≤ t →
      beta t ≤ 2*realScale α t ∧ realScale α t ≤ M*beta t ∧
      spatialWidth t ≤ 2*realSpan α t ∧ realSpan α t ≤ M*spatialWidth t := by
  obtain ⟨K,hK,h⟩ := hc
  obtain ⟨i,hi⟩ := eventually_atTop.mp h
  let B := max K (amplitude α i)
  have hB : 1 ≤ B := hK.trans (le_max_left _ _)
  refine ⟨2*B,by linarith,fun t ht => comparable_at ha ha' hB ht ?_⟩
  let j := Nat.log 2 ⌊(t:ℝ)⌋₊
  rcases le_total i j with hj|hj
  · exact (hi j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (beta_pos _).le)
  exact ((amplitude_mono ha hj).trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right (zero_le_one.trans hB) (beta_one_le _))

theorem dilate (M : ℝ) (T : ℝ≥0) :
    ∃ L : ℝ≥0, 1 ≤ L ∧ T ≤ L ∧ ∀ t : ℝ≥0, 1 ≤ t →
      M*beta t ≤ beta (L*t) ∧ M*spatialWidth t ≤ spatialWidth (L*t) := by
  obtain ⟨c,γ,hc,hγ,h⟩ := Fields.beta_growth
  obtain ⟨z,hz,hz',hz''⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (T:ℝ)).and (((tendsto_rpow_atTop hγ).const_mul_atTop hc).eventually_ge_atTop M))).exists
  let L : ℝ≥0 := ⟨z,zero_le_one.trans hz⟩
  have hL : 1 ≤ L := hz
  refine ⟨L,hL,hz',?_⟩
  intro t ht
  have ht' := zero_lt_one.trans_le ht
  have hu := le_mul_of_one_le_left ht'.le hL
  have h₁ := h t (L*t) ht hu
  rw [NNReal.coe_mul,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr ht').ne'] at h₁
  have h₂ := (le_div_iff₀ (beta_pos _)).mp (hz''.trans h₁)
  refine ⟨h₂,?_⟩
  have h₃ := (div_le_div_iff₀ (spatialWidth_pos (ht'.trans_le hu)) (beta_pos _)).mp
    (spatialWidth_ratio ht' hu).2
  apply le_of_mul_le_mul_right _ (beta_pos t)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (spatialWidth_pos ht').le]

end
end KPZ.EnvelopeMotion
