module

public import KPZ.Reference.TimeChange
public import KPZ.Profiles.Sublinear

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles

variable {x : Row} {f : Line} {ε : ℝ}

theorem Regular.input_bound (hx : Regular x) (hf : Sublinear f) (p : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ i,
      |scaledInput p n (x,f) i - p * position n i| ≤ B + ε * |position n i| := by
  obtain ⟨C,hC,hf⟩ := hf (ε/4) (by positivity)
  have hb := hx.grid_bound p (show 0 < ε/2/(1+|p|) by positivity)
  refine ⟨C + ε + |f 0|,by positivity,?_⟩
  filter_upwards [hb,hx.grid_bound p zero_lt_one,input_exact p] with n hn hg he i
  rw [he]
  let a := grid p n x i
  let b := position n i
  have ha : |a| ≤ 1 + 2*|b| := by
    have hh : |a-b| ≤ 1*(1+|b|) := hg i
    linarith [abs_sub_abs_le_abs_sub a b]
  have hp : |p| * |a-b| ≤ ε/2*(1+|b|) := by
    apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (abs_nonneg (a-b)))
    apply le_trans (mul_le_mul_of_nonneg_left (hn i) (by positivity))
    change (1+|p|)*(ε/2/(1+|p|)*(1+|b|)) ≤ _
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : 1+|p| ≠ 0)]
  change |f a - f 0 + p*a - p*b| ≤ C + ε + |f 0| + ε*|b|
  rw [add_sub_assoc,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [hp,hε,hf a,abs_sub (f a) (f 0),mul_le_mul_of_nonneg_left ha hε.le]

theorem Regular.domination (hx : Regular x) (hf : Sublinear f) {g : Line}
    (hg : Sublinear g) (p : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ i,
      scaledInput p n (x,f) i + |position n i|/2 ≤
        B + max (scaledInput (p+1) n (x,g) i) (scaledInput (p-1) n (x,g) i) := by
  obtain ⟨A,hA,ha⟩ := hx.input_bound hf p (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨C,hC,hc⟩ := hx.input_bound hg (p+1) (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨D,hD,hd⟩ := hx.input_bound hg (p-1) (by norm_num : (0:ℝ) < 1/4)
  refine ⟨A+C+D,by positivity,?_⟩
  filter_upwards [ha,hc,hd] with n h h₁ h₂ i
  have hu := (abs_le.mp (h i)).2
  rcases le_total 0 (position n i) with hi|hi
  · have hl := (abs_le.mp (h₁ i)).1
    rw [abs_of_nonneg hi] at hu hl ⊢
    apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    linarith
  · have hl := (abs_le.mp (h₂ i)).1
    rw [abs_of_nonpos hi] at hu hl ⊢
    apply le_trans _ (add_le_add_right (le_max_right _ _) _)
    linarith

end
end KPZ.Reference
