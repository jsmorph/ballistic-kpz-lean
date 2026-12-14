module

public import KPZ.Response.Rounding

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open PriceList

def meshConstant (V : ℝ≥0) (A B C E : ℝ) (r : ℕ) : ℝ :=
  2*(2*A+r) + 2*(2*E + 2*C + 8*C^3 + 4*C*(C^2+V) + 2*B)

variable {V : ℝ≥0} {A B C E k S ε b : ℝ} {m ℓ r : ℕ}

theorem meshConstant_pos (V : ℝ≥0) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hE : 0 < E)
    (r : ℕ) : 0 < meshConstant V A B C E r := by unfold meshConstant; positivity

private theorem block_root (hk : 1 ≤ k) (hS : 0 < S) (hm : 0 < m)
    (hl : (ℓ:ℝ) ≤ 2*S^2/(m*k^20)) :
    √((m*ℓ:ℕ):ℝ) ≤ 2*S/k^6 := by
  have hk' := zero_lt_one.trans_le hk
  rw [sqrt_le_iff,Nat.cast_mul]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_⟩
  calc
    _ = 2*S^2/k^20 := by field_simp
    _ ≤ 4*S^2/k^12 := by gcongr <;> norm_num
    _ = (2*S/k^6)^2 := by ring

private theorem mesh_step_error (V : ℝ≥0) (hB : 0 < B) (hC : 0 < C) (hE : 0 < E)
    (hk : 1 ≤ k) (hS : 0 < S) (hm : 0 < m)
    (hl : (ℓ:ℝ) ≤ 2*S^2/(m*k^20)) (he : ε ≤ E*S^2/((m:ℝ)^2*k^48))
    (hb : b ≤ 2*B/k^4) :
    stepError V C ε (S/k^2) (S/(m*k^24)) ℓ (m*ℓ) + ℓ*b/(2*(S/k^2)) ≤
      (2*E + 2*C + 8*C^3 + 4*C*(C^2+V) + 2*B)*S/(m*k^22) := by
  have hk' := zero_lt_one.trans_le hk
  have hr := block_root hk hS hm hl
  have hr' : √(ℓ:ℝ) ≤ 2*S/k^6 := (sqrt_le_sqrt (by
    exact_mod_cast Nat.le_mul_of_pos_left ℓ hm : (ℓ:ℝ) ≤ ↑(m*ℓ:ℕ))).trans hr
  have h₀ : √(ℓ:ℝ) ≤ 2*S :=
    hr'.trans (div_le_self (by positivity) (one_le_pow₀ hk))
  have h₁ : 2*ε/(S/(m*k^24)) ≤ 2*E*S/(m*k^22) := calc
    _ ≤ 2*(E*S^2/((m:ℝ)^2*k^48))/(S/(m*k^24)) := by gcongr
    _ = 2*E*S/(m*k^24) := by field_simp
    _ ≤ _ := by gcongr; norm_num
  have h₂ : S/(m*k^24)/(S/k^2)*(C*√(ℓ:ℝ)) ≤ 2*C*S/(m*k^22) := calc
    _ ≤ S/(m*k^24)/(S/k^2)*(C*(2*S)) := by gcongr
    _ = _ := by field_simp
  have h₃ : 2*(C*√(ℓ:ℝ))^3/(S/k^2)^2 ≤ 8*C^3*S/(m*k^22) := calc
    _ = 2*C^3*ℓ*√(ℓ:ℝ)/(S/k^2)^2 := by rw [mul_pow,pow_succ (√_),sq_sqrt (by positivity)]; ring
    _ ≤ 2*C^3*(2*S^2/(m*k^20))*(2*S/k^6)/(S/k^2)^2 := by gcongr
    _ = _ := by field_simp; ring
  have h₄ : C*√((m*ℓ:ℕ):ℝ)*((C^2+V)*ℓ)/(S/k^2)^2 ≤ 4*C*(C^2+V)*S/(m*k^22) := calc
    _ ≤ C*(2*S/k^6)*((C^2+V)*(2*S^2/(m*k^20)))/(S/k^2)^2 := by gcongr
    _ = _ := by field_simp; ring
  have h₅ : ℓ*b/(2*(S/k^2)) ≤ 2*B*S/(m*k^22) := calc
    _ ≤ ℓ*(2*B/k^4)/(2*(S/k^2)) := by gcongr
    _ ≤ (2*S^2/(m*k^20))*(2*B/k^4)/(2*(S/k^2)) := by gcongr
    _ = _ := by field_simp
  exact (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans_eq (by ring)

theorem mesh_cost {I : Finset ℤ} (V : ℝ≥0)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hE : 0 < E)
    (hk : 1 ≤ k) (hS : 0 < S) (hm : 0 < m) (hI : I.Nonempty) (hc : (I.card:ℝ) ≤ k^r)
    (hl : (ℓ:ℝ) ≤ 2*S^2/(m*k^20)) (he : ε ≤ E*S^2/((m:ℝ)^2*k^48))
    (hb : b ≤ 2*B/k^4) :
    2*(A*k*√((m*ℓ:ℕ):ℝ) + S/k^2*log I.card) +
      2*k^21 * (m * (stepError V C ε (S/k^2) (S/(m*k^24)) ℓ (m*ℓ) + ℓ*b/(2*(S/k^2)))) ≤
        meshConstant V A B C E r * (S/k) := by
  have hk' := zero_lt_one.trans_le hk
  have h₁ : A*k*√((m*ℓ:ℕ):ℝ) ≤ 2*A*S/k := calc
    _ ≤ A*k*(2*S/k^6) := mul_le_mul_of_nonneg_left (block_root hk hS hm hl) (by positivity)
    _ = 2*A*S/k^5 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hk' (le_self_pow₀ hk (by decide))
  have hl' : log I.card ≤ r*k := by
    apply (Real.log_le_log (by exact_mod_cast hI.card_pos) hc).trans
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (log_le_self hk'.le) (by positivity)
  have h₂ : S/k^2*log I.card ≤ r*S/k :=
    (mul_le_mul_of_nonneg_left hl' (by positivity)).trans_eq (by field_simp)
  have h₃ := mesh_step_error V hB hC hE hk hS hm hl he hb
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity))
      (by positivity))).trans_eq
  unfold meshConstant
  field_simp

end Response

end
end KPZ
