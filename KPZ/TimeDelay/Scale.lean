module

public import KPZ.ScaleContact.Theorem
public import KPZ.RegularLoss.Coefficient

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Fields.Contact

variable {t : ℝ≥0} {α : ℝ}

theorem scale_lower (ha : 0 < α) (ha' : α < 1/2) (ht : 1 ≤ t) :
    (t:ℝ)^α ≤ 2*realScale α t ∧ beta t ≤ 2*realScale α t := by
  let i := Nat.log 2 ⌊(t:ℝ)⌋₊
  obtain ⟨hl,hu,hs,_⟩ := bracket_scale ha.le ht
  have h₁ : amplitude α (i+1) ≤ 2*realScale α t :=
    (slow_growth (by linarith : α ≤ 1) i).trans (by gcongr)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  refine ⟨?_,(beta_mono ht' hu).trans ((beta_le_amplitude _ _).trans h₁)⟩
  apply le_trans _ h₁
  have h₂ := (realScale_dyadic α (i+1)).2
    (show ((2:ℝ)^(i+1)/2^0)^α*beta (2^0) ∈
      {y | ∃ j ≤ i+1, y = ((2:ℝ)^(i+1)/2^j)^α * beta (2^j)} from
        ⟨0,Nat.zero_le _,rfl⟩)
  rw [pow_zero,div_one,← show ((2^(i+1):ℕ):ℝ≥0) = 2^(i+1) by simp,
    realScale_nat,scale_dyadic] at h₂
  apply le_trans _ h₂
  exact (rpow_le_rpow t.coe_nonneg (by exact_mod_cast hu) ha.le).trans
    (le_mul_of_one_le_right (by positivity) (beta_one_le _))

theorem beta_limits :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      (∀ t : ℝ≥0, 1 ≤ t → beta t ≤ C*cubeScale t) ∧
      ∀ᶠ t : ℝ≥0 in atTop, c*cubeScale t ≤ beta t ∧ spatialWidth t ≤ C*(t:ℝ)^(2/3:ℝ) := by
  obtain ⟨_,_,_,b,a,_,_,_,hb,ha,_,_,_,_,_,hh,hw,_⟩ := fixed_units
  have hd := cubeScale_pos (by norm_num : (0:ℝ≥0) < 12)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((hh.eventually_le_const (show a < a+1 by linarith)).and (eventually_gt_atTop 0))
  let L := (12:ℝ)^(1/6:ℝ)
  have hL : 0 < L := by unfold L;positivity
  let C := max (beta T) (max ((a+1)/cubeScale 12) ((b+1)/L))
  have h₁ : beta T ≤ C := le_max_left _ _
  have h₂ : (a+1)/cubeScale 12 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : (b+1)/L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(a/2)/cubeScale 12,C,by positivity,(beta_one_le _).trans h₁,?_,?_⟩
  · intro t ht
    rcases le_total t T with h|h
    · have hu : 1 ≤ cubeScale t := one_le_rpow (by exact_mod_cast ht) (by norm_num)
      exact (beta_mono (zero_lt_one.trans_le ht) h).trans
        (h₁.trans (le_mul_of_one_le_right ((beta_pos T).le.trans h₁) hu))
    obtain ⟨hh,hp⟩ := hT t h
    rw [← div_le_iff₀ (cubeScale_pos hp)]
    apply le_trans _ h₂
    rw [le_div_iff₀' hd,← mul_div_assoc]
    exact hh
  filter_upwards [hh.eventually_const_le (show a/2 < a by linarith),
    hw.eventually_le_const (show b < b+1 by linarith),eventually_gt_atTop 0] with t h h' ht
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀' hd]
    exact (le_div_iff₀ (cubeScale_pos ht)).mp h
  have htp := NNReal.coe_pos.mpr ht
  rw [← div_le_iff₀ (by positivity : 0 < (t:ℝ)^(2/3:ℝ))]
  apply le_trans _ h₃
  rw [le_div_iff₀' hL,← mul_div_assoc]
  exact h'

end
end KPZ.TimeDelay
