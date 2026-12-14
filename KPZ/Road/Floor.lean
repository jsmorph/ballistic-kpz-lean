module

public import KPZ.Road.Bypass
public import KPZ.Road.Rewidth

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

variable {Λ M n : ℕ} {s w : ℝ}

theorem frame_scale (hΛ : 0 < Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (hf : 1000/s ≤ n*w) :
    Scale (frame Λ s n w) n (n*Λ^10) := by
  let f := frame Λ s n w
  obtain ⟨hr,hd,hw,hu⟩ := frame_scales Λ hs ha hf
  have hp : 0 < f.drift := by
    apply (Int.cast_pos (R := ℝ)).mp
    linarith
  have ht : f.time ≤ f.layers := by
    rw [frame_layers Λ hs ha]
    change n*(Λ:ℝ)^10 ≤ _
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (Nat.cast_nonneg _) (le_add_of_nonneg_right hs.positive.le)) (by positivity)
  refine ⟨hp,by linarith,(frame_slope_pos hΛ hs ha).le,frame_winds hΛ hs ha,
    by linarith,ht,?_,?_⟩
  · change n*(Λ:ℝ)^10 ≤ f.layers at ht
    exact_mod_cast ht
  · have h : (f.drift:ℝ) ≤ n := hu.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (show w ≤ 1 by linarith [ha.upper]))
    have hi : f.drift ≤ (n:ℤ) := by exact_mod_cast h
    change f.drift.natAbs ≤ n
    omega

theorem rule_floor (hΛ : 3 ≤ Λ) (hs : Parameters s M) (ha : Admissible M n w)
    (hf : 1000/s ≤ n*w) (r : Rule (frame Λ s n w)) :
    1/24120000 ≤ r.mean Λ := by
  have hp : 0 < Λ := by omega
  have h := ((frame_scale hp hs ha hf).bypass r ha.length).floor hΛ ha.length
  have hb := h.trans (add_le_add (r.ridge_budget hp _ _) (r.valley_budget hp _ _))
  norm_num at hb
  linarith

theorem price_floor (hs : Parameters s M) :
    ∃ b K : ℝ, 0 < b ∧ ∀ᶠ Λ : ℕ in atTop, ∀ n w, Admissible M n w → K ≤ n*w →
      b ≤ price Λ s n w := by
  refine ⟨1/24120000,1000/s,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 3] with Λ hΛ n w ha hf
  exact le_price (by omega) hs ha hf (rule_floor hΛ hs ha hf)

end
end KPZ.Road
