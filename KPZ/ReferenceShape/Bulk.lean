module

public import KPZ.ReferenceShape.Ordered
public import KPZ.ReferenceCompact.Orientation

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}

def quadratic (m : ℕ) (j : ℤ) := (2*(j:ℝ)-m)^2 / (2*m)

structure Band (D R u : ℝ) (m : ℕ) (j : ℤ) : Prop where
  step : 1 ≤ u
  size : 8192*u ≤ D
  radius : 1 ≤ R
  range : 32*R^2 ≤ D
  long : D^3 ≤ 2*m
  short : (m:ℝ) ≤ 2*D^3
  near : |(j:ℝ)-m/2| ≤ R*D^2

namespace Band

variable (h : Band D R u m j)

include h

theorem pos : 0 < D := by linarith only [h.step,h.size]

theorem length : 0 < m := by
  have hd := h.pos
  have hm : 0 < (m:ℝ) := by linarith only [show 0 < D^3 by positivity,h.long]
  exact_mod_cast hm

theorem bulk : |(j:ℝ)-m/2| ≤ m/10 := by
  have hr : 20*R ≤ D := by nlinarith only [h.radius,h.range]
  exact h.near.trans (by linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg D),h.long])

theorem price (d : Direction m j) : |d.center + quadratic m j| ≤ D := by
  have hd := h.pos
  have hm : (0:ℝ) < m := by exact_mod_cast h.length
  have hc : |d.center| ≤ 16*R^2*D := by
    apply le_of_mul_le_mul_right _ (show 0 < d.scale by exact hm.trans_le d.large)
    rw [abs_of_nonpos (center_le d),neg_mul,center_scale,neg_neg]
    have hs : |2*(j:ℝ)-m| ≤ 2*(R*D^2) := by
      rw [show 2*(j:ℝ)-m = 2*((j:ℝ)-m/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left h.near (by norm_num)
    rw [← sq_abs]
    calc
      _ ≤ (2*(R*D^2))^2 := by gcongr
      _ ≤ 16*R^2*D*d.scale := by
        linarith only [mul_le_mul_of_nonneg_left
          (show D^3 ≤ 4*d.scale by linarith [h.long,d.large]) (show 0 ≤ R^2*D by positivity)]
  have he : d.center + quadratic m j = -d.center^2 / (2*m) := by
    unfold quadratic
    field_simp
    have ha := center_scale d
    unfold Direction.center at ha ⊢
    linarith only [ha]
  rw [he,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity),
    div_le_iff₀ (by positivity)]
  have hh : |d.center| ≤ D^2 := hc.trans (by
    linarith only [mul_le_mul_of_nonneg_right h.range hd.le,show 0 ≤ R^2*D by positivity])
  rw [← sq_abs]
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) hh 2)
  linarith only [mul_le_mul_of_nonneg_left h.long hd.le]

theorem orientation :
    ∃ T : Tilt m j, T.step = 2*u/D ∧ T.error ≤ exp (-u) ∧ T.budget ≤ 8*u^2*D := by
  have hd := h.pos
  have hu := zero_lt_one.trans_le h.step
  obtain ⟨d⟩ := direction h.length h.bulk
  have hs : 2*u/D ≤ 1/4096 := by rw [div_le_iff₀ hd]; linarith only [h.size]
  let T : Tilt m j := ⟨d,2*u/D,by positivity,hs⟩
  refine ⟨T,rfl,?_,?_⟩
  · change exp (-(m*(2*u/D)^3)) ≤ exp (-u)
    rw [exp_le_exp,neg_le_neg_iff,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.long hu.le,
      mul_le_mul_of_nonneg_left (le_self_pow₀ h.step (by decide : 3 ≠ 0))
        (Nat.cast_nonneg (α := ℝ) m),show (0:ℝ) ≤ m*u by positivity]
  change (m:ℝ)*(2*u/D)^2 ≤ _
  apply (mul_le_mul_of_nonneg_right h.short (sq_nonneg _)).trans
  exact (by field_simp; norm_num : 2*D^3*(2*u/D)^2 = 8*u^2*D).le

theorem slope_shift {T : Tilt m j} (hs : T.step = 2*u/D) (p : ℝ) (hp : |p| ≤ 17) :
    |slope (T.shifted p (by linarith))| ≤ (64*R + 1088*u)/D := by
  have hd := h.pos
  have hm : (0:ℝ) < m := by exact_mod_cast h.length
  have hr := zero_lt_one.trans_le h.radius
  have h₁ : |T.rate.val-1/2| ≤ 2*R/D := by
    apply (bias_le T.toDirection h.length).trans
    rw [div_le_div_iff₀ hm hd]
    linarith only [mul_le_mul_of_nonneg_right h.near hd.le,mul_le_mul_of_nonneg_left h.long hr.le]
  let a := T.shifted p (by linarith)
  have h₂ : |a.val-T.rate.val| ≤ 17*(2*u/D) := hs ▸ T.shifted_abs p (by linarith) hp
  have h₃ := (abs_sub_le a.val T.rate.val (1/2)).trans (add_le_add h₂ h₁)
  have h₄ : a.val ∈ ReferenceShape.bulk := T.shifted_bulk _ (by linarith)
  have hx := a.property.1
  have hy := sub_pos.mpr a.property.2
  have he : slope a = 2*(a.val-1/2)/(a.val*(1-a.val)) := by
    unfold Reference.slope
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : 0 < a.val*(1-a.val))]
  have hh : 1/16 ≤ a.val*(1-a.val) := by nlinarith [h₄.1,h₄.2]
  have hu := zero_lt_one.trans_le h.step
  calc
    _ ≤ 2*(17*(2*u/D)+2*R/D)/(1/16) := by gcongr
    _ = _ := by field_simp; ring

end Band

end
end KPZ.ReferenceShape
