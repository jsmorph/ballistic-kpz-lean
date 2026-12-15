module

public import KPZ.Reference.ExponentialBound

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

variable {D m j x : ℝ}

theorem diagonal_tangent (hD : 2 ≤ D) (hm : 0 ≤ m) (hm' : m ≤ D^3)
    (hj : |2*j-m| ≤ 1) (hx : |2*x-1| ≤ 1/D) :
    |tangent m j x| ≤ 8*D := by
  have hd : 0 < D := by linarith
  have ht : (1:ℝ)/D ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hD
  have hl := abs_le.mp (hx.trans ht)
  have ha : 0 < x := by linarith
  have hb : 0 < 1-x := by linarith
  have hr : 1/8 ≤ x*(1-x) := by nlinarith [hl.1,hl.2]
  have he : tangent m j x = (m*(2*x-1)^2+(2*j-m)*(2*x-1))/(2*(x*(1-x))) := by
    unfold tangent
    field_simp
    ring
  have hv : m*(2*x-1)^2 ≤ D := by
    rw [← sq_abs]
    refine (show m*|2*x-1|^2 ≤ D^3*(1/D)^2 by gcongr).trans_eq ?_
    field_simp
  have hu : |(2*j-m)*(2*x-1)| ≤ 1/2 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hj (hx.trans ht) (abs_nonneg _) zero_le_one
  rw [he,abs_div,abs_of_pos (show 0 < 2*(x*(1-x)) by positivity),
    div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ m*(2*x-1)^2 by positivity)]
  linarith only [hD,hu,hv,mul_le_mul_of_nonneg_left hr hd.le]

variable {b : Rate} {l : ℕ} {i : ℤ}

theorem diagonal_moment (hD : 2 ≤ D) (hm : (l:ℝ) ≤ D^3)
    (hj : |2*(i:ℝ)-l| ≤ 1) (hb : |2*b.val-1| ≤ 1/(2*D)) :
    (∫⁻ w, weight (1/(4*D)) (height l w i) ∂process b) ≤
      ENNReal.ofReal (2*exp 2) := by
  have hd : 0 < D := by linarith
  have hi : 0 ≤ i := by
    have hh : (-1:ℤ) ≤ 2*i-l := by exact_mod_cast (abs_le.mp hj).1
    omega
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hD
  have he : 1/(2*D)+2*(1/(4*D)) = 1/D := by field_simp; ring
  have hpos : 0 < 1/(4*D) := by positivity
  have h₁ : |2*(b.val-1/(4*D))-1| ≤ 1/D := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have h₂ : |2*(b.val+1/(4*D))-1| ≤ 1/D := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hh (y : ℝ) (h : |2*y-1| ≤ 1/D) : y ∈ Set.Ioo (0:ℝ) 1 := by
    obtain ⟨hy,hy'⟩ := abs_le.mp (h.trans ht)
    constructor <;> linarith
  let a : Rate := ⟨_,hh _ h₁⟩
  let c : Rate := ⟨_,hh _ h₂⟩
  have h (y : ℝ) (hy : |2*y-1| ≤ 1/D) : tangent l i y ≤ 8*D :=
    (le_abs_self _).trans (diagonal_tangent hD (by positivity) hm hj hy)
  have hu := height_bound (a := a) (b := b) (c := c) hi (by positivity)
    (by positivity : (0:ℝ) < 1/(4*D)) (by simp [a]) (by simp [c]) (h _ h₁)
    (h _ (hb.trans (one_div_le_one_div_of_le hd (by linarith)))) (h _ h₂)
  rwa [show 1/(4*D)*(8*D) = (2:ℝ) by field_simp; ring] at hu

end
end KPZ.Reference
