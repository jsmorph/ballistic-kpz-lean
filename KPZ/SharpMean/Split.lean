module

public import KPZ.SharpMean.Anchor

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

/-- The two panels, with the second translated to its prescribed target.
All three shape tests use a spatial anchor at the origin. -/
structure Panels (t : ℝ≥0) (x : ℤ) (K : ℝ) (ω η ν : Slice) : Prop where
  paste : Pasting false ω η ν
  first : Anchor t K ω
  last : Anchor t K (relabel (Equiv.addRight (2*x)) η)
  whole : Anchor (t+t) K ν

def allowance (K : ℝ) := 8*K+6

variable {η₁ ν : Slice}

theorem Panels.split (h : Panels t x K ω η₁ ν) (hK : 1 ≤ K)
    (ht : K ≤ t) (hx : |(x:ℝ)| ≤ t/2) :
    ∃ z : ℤ, Q0 (t+t) 0 (2*x) ν = Q0 t 0 z ω + Q0 t z (2*x) η₁ ∧
      bill (1/2) t z ≤ allowance K*size t x*beta t ∧
      bill (1/2) t ((2*x-z:ℤ):ℝ) ≤ allowance K*size t x*beta t := by
  have ht' : 0 < (t:ℝ) := zero_lt_one.trans_le (hK.trans ht)
  have hp := NNReal.coe_pos.mp ht'
  have ht₂ := NNReal.coe_pos.mpr (add_pos hp hp)
  have hu : |((2*x:ℤ):ℝ)-↑(0:ℤ)| ≤ (1/2)*((t+t:ℝ≥0):ℝ) := by
    rw [Int.cast_zero,sub_zero,doubled,NNReal.coe_add]
    linarith
  have hl : |(((2*x:ℤ):ℝ)-↑(0:ℤ))/((t+t:ℝ≥0):ℝ)| ≤ 1/2 := by
    rwa [abs_div,abs_of_pos ht₂,div_le_iff₀ ht₂]
  have hg := h.whole 0 (2*x) (Or.inl rfl)
  have hv := hg.truePath hu (by rw [NNReal.coe_add]; linarith)
  obtain ⟨z,h₀,h₁,h₂⟩ := h.paste.cut (show reaches false ν 0 (2*x) from hv)
    (rfl : t+t = t+t)
  change Q0 (t+t) 0 (2*x) ν = Q0 t 0 z ω + Q0 t z (2*x) η₁ at h₂
  have h₃ := hg.upper hu
  rw [bill_inside hl] at h₃
  change Q0 (t+t) 0 (2*x) ν ≤ (1+1/2)*shapeCost (t+t) 0 (2*x) + _ at h₃
  rw [shape_twice] at h₃
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  have hb := mul_le_mul_of_nonneg_left
    (beta_twice hp (add_pos hp hp) (by rw [two_mul])) (zero_le_one.trans hK)
  have hs := shape_nn hp (x := 0) (y := x) (by rw [Int.cast_zero,sub_zero]; linarith)
  have he : bill (1/2) t z + bill (1/2) t (((2*x:ℤ):ℝ)-z) ≤ allowance K*size t x*beta t := by
    rw [mul_assoc,size_mul,allowance]
    linarith only [h₂,h₃,h.first.first h₀,h.last.last h₁,hb,beta_pos t,
      mul_nonneg (zero_le_one.trans hK) hs]
  refine ⟨z,h₂,?_,?_⟩
  · exact (le_add_of_nonneg_right (hq.bill_nonneg ht'.le _)).trans he
  rw [Int.cast_sub]
  exact (le_add_of_nonneg_left (hq.bill_nonneg ht'.le _)).trans he

end
end KPZ.SharpMean
