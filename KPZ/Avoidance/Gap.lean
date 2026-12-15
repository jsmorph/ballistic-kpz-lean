module

public import KPZ.Comparison.Shape.Bill
public import KPZ.InteriorDifferentiability

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape

variable {a b q p s z : ℝ}

theorem loss_slope (hb : |b| < 1) : deriv loss b = incline b := by
  have h := (profile_differentiable hb).hasDerivAt
  have he : slopePlus b = deriv profile b :=
    h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  rw [incline,he]
  exact (h.const_sub speed).deriv

theorem intermediate (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hd : deriv loss a < deriv loss b) :
    ∃ r : ℝ, a < r ∧ r < b ∧ deriv loss a < deriv loss r ∧ deriv loss r < deriv loss b := by
  have hh : Set.Icc a b ⊆ Set.Ioo (-1:ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1],hx.2.trans_lt hb⟩
  have hc : ContinuousOn (deriv loss) (Set.Icc a b) := by
    refine ((profile_deriv_continuous (fun _ h => profile_differentiable h)).neg.mono hh).congr ?_
    intro x hx
    exact ((profile_differentiable (abs_lt.mpr (hh hx))).hasDerivAt.const_sub speed).deriv
  obtain ⟨d,hd₁,hd₂⟩ := exists_between hd
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hab.le hc (Set.mem_Icc.mpr ⟨hd₁.le,hd₂.le⟩)
  subst d
  exact ⟨r,lt_of_le_of_ne hr.1 (by rintro rfl; exact lt_irrefl _ hd₁),
    lt_of_le_of_ne hr.2 (by rintro rfl; exact lt_irrefl _ hd₂),hd₁,hd₂⟩

theorem excess (ha : Cone a) (hab : a < b) (hb : b ≤ q) (hq : Cone q)
    (hd : deriv loss a < deriv loss b) :
    ∃ c : ℝ, 0 < c ∧ ∀ p s z : ℝ, |p| ≤ incline a → 0 < s → b*s ≤ |z| →
      (speed-dual p)*s + p*z + c*s ≤ bill q s z := by
  obtain ⟨r,hr,hr',hd',_⟩ := intermediate ha.pos.le hab (hb.trans_lt hq.lt) hd
  have h : Cone r := ⟨ha.pos.trans hr,hr'.trans_le hb |>.trans hq.lt⟩
  rw [loss_slope ha.interior,loss_slope h.interior] at hd'
  refine ⟨(incline r-incline a)*(b-r),mul_pos (sub_pos.mpr hd') (sub_pos.mpr hr'),?_⟩
  intro p s z hp hs hz
  have hw := hq.bill_support (p := incline r)
    (by rw [abs_of_nonneg h.incline_nonneg]; exact h.incline_mono hq (hr'.le.trans hb)) hs |z|
  rw [bill_abs,h.contact] at hw
  have hu := le_dual |p| h.interior.le
  rw [dual_abs] at hu
  have hv := le_abs_self (p*z)
  rw [abs_mul] at hv
  linarith only [hw,hv,mul_le_mul_of_nonneg_right hu hs.le,
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr (hp.trans hd'.le)),
    mul_le_mul_of_nonneg_right hp (mul_nonneg (sub_nonneg.mpr hr'.le) hs.le)]

end
end KPZ.Avoidance
