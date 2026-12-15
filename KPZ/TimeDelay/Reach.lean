module

public import KPZ.TimeDelay.Compare

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Fields.Contact


variable {α D k K C N R E T : ℝ} {l : ℕ} {t : ℝ≥0} {ω : Slice} {i j : ℤ}

theorem below (ha : 0 < α) (ha' : α < 1/2) (hl : 1 ≤ l) (D K C N : ℝ) :
    ∀ᶠ t : ℝ≥0 in atTop, K * (2*(D*N*realSpan α t))^2 / (l*(t:ℝ)) +
      C*log N^2*realScale α t < speed * (l*(t:ℝ)) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast zero_lt_one.trans_le hl
  obtain ⟨hs,hw⟩ := sublinear ha ha'
  have h := ((((hw.const_mul (2*(D*N))).pow 2).const_mul K).div_const l).add
    (hs.const_mul (C*log N^2))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at h
  filter_upwards [h.eventually_lt_const (mul_pos speed_pos hl'),eventually_gt_atTop 0]
    with t h ht
  have ht' := NNReal.coe_pos.mpr ht
  rw [← mul_assoc speed,← div_lt_iff₀ ht']
  convert h using 1
  field_simp

theorem reachable (h : Between T R k K E ω) (hK : 0 < K) (hT : 0 < T)
    (hb : K * (2*R)^2 / T + E < speed*T) (hi : |(i:ℝ)| ≤ R) (hj : |(j:ℝ)| ≤ R) :
    ∃ a : ℕ, passageScore i j ω = ↑a := by
  have hsq : ((j:ℝ)-i)^2 ≤ (2*R)^2 := by
    apply sq_le_sq'
    · linarith [(abs_le.mp hj).1,(abs_le.mp hi).2]
    · linarith [(abs_le.mp hj).2,(abs_le.mp hi).1]
  have hlt := ((h i hi j hj).2.trans (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK.le) hT.le) E)).trans_lt hb
  cases he : passageScore i j ω using WithBot.recBotCoe with
  | bot => simp [score0,he] at hlt
  | coe a => exact ⟨a,rfl⟩

end
end KPZ.TimeDelay
