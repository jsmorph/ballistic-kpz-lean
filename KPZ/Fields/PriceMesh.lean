module

public import KPZ.Fields.PriceIndex

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Separation Real

variable {α : ℝ} {a : PriceScales} {i j : ℕ} {w : ℕ → ℝ}

def discount (a : PriceScales) := a.f/(2*a.ratio)

theorem discount_pos (a : PriceScales) : 0 < discount a :=
  div_pos a.factor (mul_pos (by norm_num) a.ratio_pos)

theorem mesh_accuracy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ x : ℝ, |x| ≤ 199/200 →
      |loss x - Penalty.deficit (penalty i) x| ≤ ε*(1/4:ℝ)^i := by
  obtain ⟨C,hC,h⟩ := Penalty.shape_comparison (by norm_num : (199:ℝ)/200 < 1)
  have hh := (diagonal_error (by norm_num : (0:ℝ) < 1/4) (by norm_num : 1 < (2:ℕ)^100)
    (by norm_num)).const_mul (2*C)
  rw [mul_zero] at hh
  filter_upwards [penalty_limit.eventually h,hh.eventually_le_const hε] with i hi hl x hx
  have h₁ := abs_le.mp (hi 0 (by norm_num))
  have h₂ := abs_le.mp (hi x hx)
  rw [profile_zero] at h₁
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hl
  change 2*C*√(Penalty.meshError (penalty i)) ≤ _ at hl
  unfold loss Penalty.deficit Penalty.v
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hl]

theorem rate_floor {k : ℕ} (h : price α j ≤ a.rate 0)
    (hk : k ≤ index a α j) (hj : j ≤ i+i) :
    a.f*(1/4:ℝ)^i ≤ a.rate k :=
  (mul_le_mul_of_nonneg_left (price_floor α hj) a.factor.le).trans
    ((index_lower h).trans (rate_anti a hk))

theorem discounted_loss (hw : Widths (penalty i) a.f w)
    (he : ∀ x : ℝ, |x| ≤ 199/200 →
      |loss x - Penalty.deficit (penalty i) x| ≤ discount a * (1/4:ℝ)^i)
    (hj : j ≤ i+i) (h : price α j ≤ a.rate 0) :
    discount a * price α j ≤ loss (w (index a α j + 1)) ∧
      loss (w (index a α j + 1)) ≤ price α j := by
  let k := index a α j
  let u := w (k+1)
  have h₀ := abs_le.mp (he u (by rw [abs_of_pos (hw.pos _)]; exact hw.upper _))
  rw [show Penalty.deficit (penalty i) u = level a.f (k+1) from hw.value _] at h₀
  have hr := a.ratio_pos
  have h₁ := index_lower h
  have h₂ := index_upper a α j
  have h₃ := mul_le_mul_of_nonneg_left (price_floor α hj) (discount_pos a).le
  have h₄ : 2*discount a * price α j ≤ level a.f (k+1) := by
    apply le_of_mul_le_mul_left _ hr
    change _ ≤ a.rate k
    apply le_trans _ h₁
    unfold discount
    field_simp
    exact le_rfl
  have h₅ : 2*level a.f (k+1) ≤ price α j :=
    (mul_le_mul_of_nonneg_right (by linarith [a.large,a.ratio_lower] : 2 ≤ a.ratio)
      (level_pos a.factor _).le).trans h₂
  change discount a * price α j ≤ loss u ∧ loss u ≤ price α j
  constructor <;> linarith only [h₀,h₃,h₄,h₅,price_pos α j]

theorem mesh_width (hw : Widths (penalty i) a.f w)
    (he : ∀ x : ℝ, |x| ≤ 199/200 →
      |loss x - Penalty.deficit (penalty i) x| ≤ discount a * (1/4:ℝ)^i)
    (hj : j ≤ i+i) (h : price α j ≤ a.rate 0) :
    discount a * angle α j ≤ w (index a α j+1) ∧
      w (index a α j+1) ≤ angle α j := by
  obtain ⟨h₁,h₂⟩ := discounted_loss hw he hj h
  have h₃ := hw.pos (index a α j+1)
  have h₄ : w (index a α j+1) ≤ angle α j := le_width ⟨h₃.le,hw.le_one _⟩ h₂
  refine ⟨?_,h₄⟩
  have hl := (div_le_div_iff₀ h₃ (angle_pos _ _)).mp (loss_secant h₃ h₄ (angle_one _ _))
  apply le_of_mul_le_mul_left _ (price_pos α j)
  have hh : loss (angle α j) ≤ price α j := loss_width_le (price_pos _ _).le
  linarith only [hl,mul_le_mul_of_nonneg_right h₁ (angle_pos α j).le,
    mul_le_mul_of_nonneg_right hh h₃.le]

theorem price_mesh (a : PriceScales) (hα : α ≤ 1/2) :
    ∀ᶠ i : ℕ in atTop, ∀ w, Widths (penalty i) a.f w →
      ∀ j, i ≤ j → j ≤ i+i →
        a.f*(1/4:ℝ)^i ≤ a.rate (index a α j) ∧
        a.f*price α j ≤ a.rate (index a α j) ∧
        a.rate (index a α j) ≤ price α j ∧
        discount a * angle α j ≤ w (index a α j+1) ∧
        w (index a α j+1) ≤ angle α j := by
  filter_upwards [mesh_accuracy (discount_pos a),(price_limit hα).eventually_le_const
    (a.rate_pos 0)] with i he hi w hw j hij hj
  have h := (price_anti (by linarith : α ≤ 1) hij).trans hi
  exact ⟨rate_floor h le_rfl hj,index_lower h,index_upper _ _ _,mesh_width hw he hj h⟩

end Contact

end
end KPZ.Fields
