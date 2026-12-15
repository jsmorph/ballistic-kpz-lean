module

public import KPZ.ReferenceShape.Tilt

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}

theorem direction (hm : 0 < m) (hj : |(j:ℝ) - m/2| ≤ m/10) :
    Nonempty (Direction m j) := by
  have h₀ : (0:ℝ) < m := by exact_mod_cast hm
  rw [abs_le] at hj
  let a := Real.sqrt ((m:ℝ)-j)
  let b := Real.sqrt (j:ℝ)
  have ha : 0 < a := Real.sqrt_pos_of_pos (by linarith)
  have hb : 0 < b := Real.sqrt_pos_of_pos (by linarith)
  have hs : a^2 = (m:ℝ)-j := Real.sq_sqrt (by linarith)
  have ht : b^2 = (j:ℝ) := Real.sq_sqrt (by linarith)
  have hl : 3*b ≤ 5*a := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hs,ht,hj,h₀]
  have hu : 3*a ≤ 5*b := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hs,ht,hj,h₀]
  have he : a/(a+b) ∈ Icc (3/8:ℝ) (5/8) := by
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hi : a/(a+b) ∈ Ioo (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  refine ⟨⟨⟨_,hi⟩,(a+b)^2,by positivity,he,?_,?_⟩⟩ <;> dsimp
  · rw [← ht,show 1-a/(a+b) = b/(a+b) by field_simp;ring]
    field_simp
  rw [← hs]
  field_simp

variable (d₀ : Direction m j)

theorem bias : (2*(j:ℝ)-m) = d₀.scale * (1-2*d₀.rate.val) := by
  linarith only [d₀.left,d₀.right]

theorem center_eq : d₀.center = -(d₀.scale * (1-2*d₀.rate.val)^2) := by
  unfold Direction.center
  linarith only [d₀.left,d₀.right]

theorem center_le : d₀.center ≤ 0 := by
  rw [center_eq]
  exact neg_nonpos.mpr (mul_nonneg d₀.nonneg (sq_nonneg _))

theorem center_scale : d₀.center*d₀.scale = -(2*(j:ℝ)-m)^2 := by
  rw [center_eq,bias d₀]
  ring

theorem bias_le (hm : 0 < m) :
    |d₀.rate.val-1/2| ≤ |(j:ℝ)-m/2| / m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hp,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right d₀.large (abs_nonneg _))
  rw [← abs_of_nonneg d₀.nonneg,← abs_mul]
  exact le_of_eq <| abs_eq_abs.mpr (Or.inr (by linarith only [bias d₀]))

end
end KPZ.ReferenceCompact
