module

public import KPZ.Interpolation.Rectangle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace KPZ.Interpolation

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type*} {z z' : Quad} {i j : Vertex}
  {F G : Vertex → Ω → ℝ} {X T C D α : ℝ}

variable [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

theorem weighted_dist {x y w t : ℝ} {a b : ℤ} (ht : 0 < t)
    (h : w*|(a:ℝ)-b| ≤ |t*x-t*y|) :
    w*dist ((a:ℝ)/t) ((b:ℝ)/t) ≤ dist x y := by
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos ht,← mul_div_assoc,div_le_iff₀ ht,
    Real.dist_eq,mul_comm _ t]
  rw [← mul_sub,abs_mul,abs_of_pos ht] at h
  exact h

theorem weighted_norm {f : Ω → ℝ} {w d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hα : 0 < α) (hα' : α ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (h : w*d ≤ D)
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal (C*d^α)) :
    eLpNorm (w • f) p μ ≤ ENNReal.ofReal (C*D^α) := by
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal hw]
  apply (mul_le_mul_right hf _).trans
  rw [← ENNReal.ofReal_mul hw,mul_left_comm]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC
  apply le_trans _ (Real.rpow_le_rpow (mul_nonneg hw hd) h hα.le)
  rw [Real.mul_rpow hw hd]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases hw.eq_or_lt with rfl|hw
  · exact Real.rpow_nonneg (by norm_num) _
  exact (Real.rpow_one _).ge.trans (Real.rpow_le_rpow_of_exponent_ge hw hw' hα')

theorem weighted_pair {w : ℝ} (hX : 0 < X) (hT : 0 < T)
    (hw : 0 ≤ w)
    (h₁ : w*|(i.1:ℝ)-j.1| ≤ |X*z.1-X*z'.1|)
    (h₂ : w*|(i.2.1:ℝ)-j.2.1| ≤ |T*z.2.1-T*z'.2.1|)
    (h₃ : w*|(i.2.2.1:ℝ)-j.2.2.1| ≤ |X*z.2.2.1-X*z'.2.2.1|)
    (h₄ : w*|(i.2.2.2:ℝ)-j.2.2.2| ≤ |T*z.2.2.2-T*z'.2.2.2|) :
    w*dist (embed X T i) (embed X T j) ≤ dist z z' := by
  simp only [embed,Prod.dist_eq,mul_max_of_nonneg _ _ hw]
  exact max_le_max (weighted_dist hX h₁)
    (max_le_max (weighted_dist hT h₂)
      (max_le_max (weighted_dist hX h₃) (weighted_dist hT h₄)))

theorem paired_rectangles (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : ∀ i j, Corners z i → Corners z' j → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      w*|(i.1:ℝ)-j.1| ≤ |z.1-z'.1| →
      w*|(i.2.1:ℝ)-j.2.1| ≤ |z.2.1-z'.2.1| →
      w*|(i.2.2.1:ℝ)-j.2.2.1| ≤ |z.2.2.1-z'.2.2.1| →
      w*|(i.2.2.2:ℝ)-j.2.2.2| ≤ |z.2.2.2-z'.2.2.2| →
      eLpNorm (w • (F i - G j)) p μ ≤ ENNReal.ofReal C) :
    eLpNorm (rectangle z F - rectangle z' G) p μ ≤ ENNReal.ofReal (81*C) := by
  rw [← one_smul ℝ (rectangle z F - rectangle z' G),show 81*C = 3*(3*(3*(3*C))) by ring]
  unfold rectangle
  apply Pairs.bound _ hp zero_le_one (by positivity)
  intro i i' hi hi' a ha ha' h₁
  apply Pairs.bound _ hp ha (by positivity)
  intro j j' hj hj' b hb hb' h₂
  apply Pairs.bound _ hp hb (by positivity)
  intro k k' hk hk' c hc hc' h₃
  apply Pairs.bound _ hp hc hC
  intro l l' hl hl' w hw hw' h₄
  apply h (i,j,k,l) (i',j',k',l') ⟨hi,hj,hk,hl⟩ ⟨hi',hj',hk',hl'⟩ w hw
    (hw'.trans (hc'.trans (hb'.trans ha')))
  · rw [one_mul] at h₁
    exact (mul_le_mul_of_nonneg_right (hw'.trans (hc'.trans hb')) (abs_nonneg _)).trans h₁
  · exact (mul_le_mul_of_nonneg_right (hw'.trans hc') (abs_nonneg _)).trans
      (h₂.trans (mul_le_of_le_one_left (abs_nonneg _) ha'))
  · exact (mul_le_mul_of_nonneg_right hw' (abs_nonneg _)).trans
      (h₃.trans (mul_le_of_le_one_left (abs_nonneg _) (hb'.trans ha')))
  exact h₄.trans (mul_le_of_le_one_left (abs_nonneg _) (hc'.trans (hb'.trans ha')))

theorem increment (hp : 1 ≤ p) (hX : 0 < X) (hT : 0 < T) (hC : 0 ≤ C)
    (hα : 0 < α) (hα' : α ≤ 1)
    (h : ∀ i j, Corners (scale X T z) i → Corners (scale X T z') j →
      eLpNorm (F i-F j) p μ ≤ ENNReal.ofReal (C*dist (embed X T i) (embed X T j)^α)) :
    eLpNorm (rectangle (scale X T z) F - rectangle (scale X T z') F) p μ ≤
      ENNReal.ofReal (81*C*dist z z' ^ α) := by
  rw [mul_assoc]
  apply paired_rectangles hp (by positivity)
  intro i j hi hj w hw hw' h₁ h₂ h₃ h₄
  exact weighted_norm hC dist_nonneg hα hα' hw hw'
    (weighted_pair hX hT hw h₁ h₂ h₃ h₄) (h _ _ hi hj)

theorem line_le {x : ℝ} {f : ℤ → Ω → ℝ} (hp : 1 ≤ p)
    (h : ∀ i, Corner x i → eLpNorm (f i) p μ ≤ ENNReal.ofReal C) :
    eLpNorm (line x f) p μ ≤ ENNReal.ofReal C := by
  have hx := Int.fract_nonneg x
  have hy := sub_nonneg.mpr (Int.fract_lt_one x).le
  unfold line
  apply (eLpNorm_add_le hp).trans
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.eNorm_eq_ofReal hx,
    Real.eNorm_eq_ofReal hy]
  apply (add_le_add (mul_le_mul_right (h _ (.inl rfl)) _)
    (mul_le_mul_right (h _ (.inr rfl)) _)).trans
  rw [← add_mul,← ENNReal.ofReal_add hy hx,sub_add_cancel,ENNReal.ofReal_one,one_mul]

theorem rectangle_le (hp : 1 ≤ p)
    (h : ∀ i, Corners z i → eLpNorm (F i) p μ ≤ ENNReal.ofReal C) :
    eLpNorm (rectangle z F) p μ ≤ ENNReal.ofReal C :=
  line_le hp fun i hi => line_le hp fun j hj => line_le hp fun k hk =>
    line_le hp fun l hl => h (i,j,k,l) ⟨hi,hj,hk,hl⟩

end
end KPZ.Interpolation
