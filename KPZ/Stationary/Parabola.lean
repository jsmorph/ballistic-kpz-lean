module

public import KPZ.Reference.Convergence

@[expose] public section

namespace KPZ.Stationary

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {a b c d x y z v p q s t u ε δ C R : ℝ}

def Parabola (τ : Time) (ε y : ℝ) (F : Passage) : Prop :=
  ∀ v : ℝ, |fieldAt F 0 τ.val τ.property (y+τ.val*v) y + τ.val*v^2| ≤
    ε*(τ.val*v^2) + ε*τ.val

theorem score (h : Parabola τ ε y F) (hε : 0 ≤ ε)
    (hf : ∀ x, |f x - p*x| ≤ C + ε*|x|) (hC : C ≤ ε*τ.val)
    (hy : |y| ≤ τ.val) (v : ℝ) :
    |(offer τ (f,F) y (y+τ.val*v) - p*y)/τ.val - (p*v-v^2)| ≤ ε*(4+2*v^2) := by
  have ht : 0 < τ.val := τ.property
  have hx := abs_add_le y (τ.val*v)
  rw [abs_mul,abs_of_pos ht] at hx
  have hv : |v| ≤ 1+v^2 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg (v-1),sq_nonneg (v+1)]
  have he := mul_le_mul_of_nonneg_left
    (hx.trans (add_le_add hy (mul_le_mul_of_nonneg_left hv ht.le))) hε
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  simp only [offer]
  apply abs_le.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf (y+τ.val*v))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h v)
  constructor <;> linarith only [hC,he,h₁,h₂,h₃,h₄]

theorem near (hε : 0 ≤ ε) (he : ε ≤ 1/8)
    (h : p*(p/2)-(p/2)^2-ε*(4+2*(p/2)^2) ≤ p*v-v^2+ε*(4+2*v^2)) :
    (v-p/2)^2 ≤ ε*(16+12*(p/2)^2) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show v^2 ≤ 2*(v-p/2)^2+2*(p/2)^2 by nlinarith [sq_nonneg (v-p)]) hε
  have h₂ := mul_le_mul_of_nonneg_right he (sq_nonneg (v-p/2))
  linarith only [h,h₁,h₂]

theorem optimizer (h : Parabola τ ε y F) (hε : 0 ≤ ε) (he : ε ≤ 1/8)
    (hf : ∀ x, |f x - p*x| ≤ C + ε*|x|) (hC : C ≤ ε*τ.val)
    (hy : |y| ≤ τ.val) (hx : ∀ z, offer τ (f,F) y z ≤ offer τ (f,F) y x) :
    ((x-y)/τ.val-p/2)^2 ≤ ε*(16+12*(p/2)^2) := by
  let v := (x-y)/τ.val
  have hi : y+τ.val*v = x := by rw [show τ.val*v = x-y from mul_div_cancel₀ _ τ.property.ne'];ring
  have ht := score h hε hf hC hy
  apply near hε he
  have h₁ := (abs_le.mp (ht (p/2))).1
  have h₂ := (abs_le.mp (ht v)).2
  rw [hi] at h₂
  have h₃ := div_le_div_of_nonneg_right (sub_le_sub (hx (y+τ.val*(p/2))) (le_refl (p*y))) τ.property.le
  dsimp only [v] at h₂
  linarith only [h₁,h₂,h₃]

end
end KPZ.Stationary
