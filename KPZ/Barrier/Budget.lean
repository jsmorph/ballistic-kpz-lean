module

public import KPZ.Barrier.Exception

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {m L A k : ℕ} {Z : Zone} {c : ℝ}

def neighborhood (D : Box) (m : ℕ) : Zone := ⟨D,100*m,by positivity⟩

theorem panel_budget (hm : 1 ≤ (m:ℝ)) (hL : (L:ℝ) ≤ (m:ℝ)^(1.245:ℝ)) :
    (L:ℝ) * ((m:ℝ)^(3/4:ℝ)+40) ≤ 1000*(m:ℝ)^2 := by
  have hm' := zero_lt_one.trans_le hm
  have h₁ := rpow_le_rpow_of_exponent_le hm (by norm_num : (1.245:ℝ) ≤ 2)
  have h₂ := rpow_le_rpow_of_exponent_le hm (by norm_num : (1.245:ℝ)+(3/4) ≤ 2)
  rw [rpow_two] at h₁ h₂
  rw [rpow_add hm'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (m:ℝ)^(3/4:ℝ))
  linarith only [h₁,h₂,h₃,hL,sq_nonneg (m:ℝ)]

theorem budget (D : Box) (hc : 0 < c) (hc' : c ≤ 1)
    (hA : 10000 ≤ A) (hA' : 400000000 ≤ c*A)
    (hm : 10 ≤ m) (hAm : (A:ℝ) ≤ (m:ℝ)^(0.005:ℝ))
    (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ (m:ℝ)^(0.24:ℝ)) :
    (↑(A*k*m:ℕ):ℝ) ≤ (m:ℝ)^(1.245:ℝ) ∧
    Parameters (neighborhood D m) m (A*k*m) ((m:ℝ)^(3/4:ℝ)) c ∧
    Bounds (neighborhood D m) (A*k*m) (10000*m) (c/100)
      (k*(2*(500000*m))) (500000*m) := by
  have hm' : 10 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₁ : 1 ≤ (m:ℝ) := by linarith
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hL : (↑(A*k*m:ℕ):ℝ) ≤ (m:ℝ)^(1.245:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,show (1.245:ℝ) = 0.005+0.24+1 by norm_num,
      rpow_add hm₀,rpow_add hm₀,rpow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hAm hk' (by positivity) (by positivity)) hm₀.le
  have hL' : 10000*m ≤ A*k*m := by
    exact Nat.mul_le_mul_right _ (hA.trans (Nat.le_mul_of_pos_right A hk))
  have he : (m:ℝ)^(3/4:ℝ) ≤ m := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hm₁ (by norm_num : (3/4:ℝ) ≤ 1)
  refine ⟨hL,⟨hm,by omega,le_rfl,hc',hc,by positivity,by linarith,panel_budget hm₁ hL⟩,
    ⟨by positivity,by positivity,by linarith,?_,by exact_mod_cast hL',?_,?_⟩⟩
  · change 12*(100*(m:ℝ)) ≤ _
    linarith
  · simp only [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hA' (show 0 ≤ (k:ℝ)*m by positivity)]
  linarith only [mul_le_mul_of_nonneg_right speed_ten hm₀.le,hm₀]

end
end KPZ.Barrier
