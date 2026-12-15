module

public import KPZ.Superlinear.Tilt

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

namespace Linear

variable (F : Linear α)

theorem deficit (J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in F.l, ∀ H : ℕ, H ≤ duration i →
      let t : ℝ≥0 := H + duration (i+J)
      ε ≤ (clocks t).real (failure t (F.low i) (amplitude α i)) := by
  obtain ⟨C,hC,hc⟩ := F.cost_norm (p := 2) (by norm_num) (by norm_num)
  obtain ⟨ε,hε,h⟩ := failure_floor (show 0 < C*2^(J+1) by positivity)
  refine ⟨ε,hε,?_⟩
  filter_upwards [F.eventually ((tendsto_add_atTop_nat (J+1)).eventually hc),
    F.small (1/(4*2^(J+1))) (by positivity)] with i he hl H hH
  let n := H + duration (i+J)
  have hn : n ≤ duration (i+(J+1)) := by
    have hu := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.le_add_right i J)
    unfold n duration at *
    rw [← Nat.add_assoc,pow_succ]
    omega
  have hn' : (n:ℝ) ≤ 2^(i+(J+1)) := by
    simpa only [cast_duration] using (Nat.cast_le (α := ℝ) |>.mpr hn)
  have hh : 1/2*2^(i+(J+1)) ≤ (n:ℝ) := by
    rw [← Nat.add_assoc,pow_succ]
    unfold n
    rw [Nat.cast_add,cast_duration]
    linarith only [Nat.cast_nonneg (α := ℝ) H]
  have ha := amplitude_pos α i
  change ε ≤ (clocks ((H:ℝ≥0) + duration (i+J))).real _
  rw [← Nat.cast_add]
  apply h _ _ n ha (F.pos i)
  · rw [NNReal.coe_natCast]
    apply (mul_le_mul hl hn' (by positivity) (by have := price_pos α i; positivity)).trans
    rw [pow_add (2:ℝ) i (J+1),price]
    exact le_of_eq (by field_simp)
  have hb := he n hh hn 0 (by
    have hρ := F.rho
    have hv := angle_pos α (i+(J+1))
    rw [Int.cast_zero,abs_zero]
    positivity)
  apply (square_of_norm hb).trans
  apply pow_le_pow_left₀ (mul_pos hC (amplitude_pos _ _)).le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.growth_bound i (J+1)) hC.le

end Linear

end
end KPZ.Superlinear
