module

public import KPZ.Calibration.Range
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

theorem summable_stretched_exp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Summable (fun j : ℤ => exp (-(a*|(j : ℝ)|^r))) := by
  have hs : Summable (fun n : ℕ => exp (-(a*(n : ℝ)^r))) := by
    apply Summable.of_norm_bounded_eventually
      (summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop hr).def (half_pos ha)),eventually_gt_atTop 0] with n hl hn
    have hp : 0 < (n : ℝ) := by positivity
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),rpow_def_of_pos hp (-2),exp_le_exp]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hp _)] at hl
    linarith [le_abs_self (log (n : ℝ))]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hs

private def tailMass (a r : ℝ) := ∑' j : ℤ, exp (-(a*|(j : ℝ)|^r))

private theorem tailMass_nonneg (a r : ℝ) : 0 ≤ tailMass a r := tsum_nonneg fun _ => (exp_pos _).le

private theorem cell_sum {a r D T : ℝ} (ha : 0 < a) (hr : 0 < r) (hD : 0 ≤ D) (hT : 1 ≤ T) :
    ∃ f : ℤ → ℝ, Summable f ∧ (∑' j, f j) ≤ (2*D + 1 + tailMass a r)*T ∧
      (∀ j : ℤ, |(j : ℝ)| ≤ D*T → 1 ≤ f j) ∧ (∀ j : ℤ, exp (-(a*|(j : ℝ)|^r)) ≤ f j) := by
  let S := window 0 ⌊D*T⌋₊
  let g (j : ℤ) : ℝ := if j ∈ S then 1 else 0
  have hz (j) (hj : j ∉ S) : g j = 0 := ite_eq_right hj
  have hg : Summable g := summable_of_ne_finset_zero hz
  have he : ∑' j, g j = (S.card : ℝ) := by
    rw [tsum_eq_sum hz]
    calc
      _ = ∑ _j ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun j hj => ite_eq_left hj
      _ = _ := by simp
  have hs := summable_stretched_exp ha hr
  refine ⟨fun j => g j + exp (-(a*|(j : ℝ)|^r)),hg.add hs,?_,?_,?_⟩
  · rw [hg.tsum_add hs,he]
    unfold S
    rw [window_card]
    push_cast
    have ht : 0 ≤ T := zero_le_one.trans hT
    have h₁ := Nat.floor_le (show 0 ≤ D*T by positivity)
    have h₂ := le_mul_of_one_le_right (tailMass_nonneg a r) hT
    unfold tailMass at *
    linarith
  · intro j hj
    have hmem : j ∈ S := by
      rw [mem_window,sub_zero]
      apply Nat.le_floor
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact hj
    simp only [g,ite_eq_left hmem]
    exact le_add_of_nonneg_right (exp_pos _).le
  · intro j
    exact le_add_of_nonneg_left (by unfold g; split <;> norm_num)

theorem cell_pressure_sum_rpow {a r D : ℝ} (ha : 0 < a) (hr : 0 < r) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 < L ∧ ∀ {m : ℕ} {q T Y : ℝ} {s : ℝ≥0}, 0 < m → 0 ≤ q → 0 < s →
      1 ≤ T → 0 < Y → (∀ j, CellBound m q s j Y) →
      (∀ j : ℤ, D*T < |(j : ℝ)| → CellBound m q s j (exp (-(a*|(j : ℝ)|^r)) * Y)) →
      s * pressure q ≤ log (L*T*Y) := by
  have h := tailMass_nonneg a r
  refine ⟨2*D + 1 + tailMass a r,by positivity,?_⟩
  intro m q T Y s hm hq hs hT hY hnear hfar
  obtain ⟨f,hf,hb,h1,h2⟩ := cell_sum ha hr hD hT
  have ht := zero_lt_one.trans_le hT
  apply cell_pressure hm hq hs (hf.mul_right Y) _ (by positivity)
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hb hY.le
  intro j
  rcases le_or_gt |(j : ℝ)| (D*T) with hj|hj
  · exact (hnear j).mono (le_mul_of_one_le_left hY.le (h1 j hj))
  · exact (hfar j hj).mono (mul_le_mul_of_nonneg_right (h2 j) hY.le)

theorem cell_pressure_sum {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 < L ∧ ∀ {m : ℕ} {q T Y : ℝ} {s : ℝ≥0}, 0 < m → 0 ≤ q → 0 < s →
      1 ≤ T → 0 < Y → (∀ j, CellBound m q s j Y) →
      (∀ j : ℤ, D*T < |(j : ℝ)| → CellBound m q s j (exp (-(a*|(j : ℝ)|)) * Y)) →
      s * pressure q ≤ log (L*T*Y) := by
  simpa only [Real.rpow_one] using cell_pressure_sum_rpow ha zero_lt_one hD

end Calibration

end
end KPZ
