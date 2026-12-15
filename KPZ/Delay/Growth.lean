module

public import KPZ.Delay.Horizon
public import KPZ.Intrinsic.Meeting

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Real Calibration Fields

variable {n m : ℕ} {d : ℤ}

theorem common : ∀ᶠ n : ℕ in atTop,
    ∃ R : ℕ, ⌊spatialWidth n⌋₊ ≤ R ∧
      (clocks (n^2:ℕ)).real {ω | ¬CommonEnd R ω} ≤ 1/4 := by
  obtain ⟨a,e,D,ha,he,_,h⟩ := common_endpoints (show (0:ℝ) < 1 by norm_num)
  have ht := ((tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually h,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn h he
  have hw := width_pos_nat hn
  rw [NNReal.coe_natCast,show (1:ℝ)+1 = 2 by norm_num,NNReal.rpow_two] at h
  rw [Nat.cast_pow]
  exact ⟨_,Nat.floor_mono (le_mul_of_one_le_left hw.le
    (one_le_rpow (by exact_mod_cast hn) ha.le)),h.trans he.le⟩

theorem flat_step : ∀ᶠ n : ℕ in atTop, ∀ d : ℤ, 0 < d → (d:ℝ) ≤ spatialWidth n →
    1 ≤ 4*constant*(log n)^2*flatStep (n^2:ℕ) (flatLevel 0) d := by
  filter_upwards [eventually_ge_atTop 8,common] with n hn h d hd hr
  obtain ⟨R,hR,hc⟩ := h
  have hm : d ∈ window 0 R := by
    have h₁ : d.natAbs ≤ ⌊spatialWidth n⌋₊ := Nat.le_floor (by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hd]
      exact hr)
    rw [mem_window]
    omega
  have hstep := finite hd hm (n^2) (shells n)
  have h₁ : 1 ≤ 4*cost (limit (shells n))*flatStep (n^2:ℕ) (flatLevel 0) d := by
    linarith only [hstep,hc,failure_small hn,long_small_at_square hn]
  have h₂ : 0 ≤ flatStep (n^2:ℕ) (flatLevel 0) d :=
    nonneg_of_mul_nonneg_right (zero_le_one.trans h₁)
      (mul_pos (by norm_num) (cost_pos _))
  rw [mul_assoc 4 constant]
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shell_cost hn) (by norm_num)) h₂)

theorem flat_growth : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ spatialWidth n →
    (m:ℝ) ≤ 8*constant*(log n)^2*flatSecond (n^2:ℕ) (flatLevel 0) m := by
  filter_upwards [flat_step] with n h m hm hw
  let V := fun d : ℕ => flatSecond (n^2:ℕ) (flatLevel 0) d
  have h₁ (d : ℕ) (hd : d ∈ Finset.range (m-1)) :
      (1:ℝ) ≤ 4*constant*(log n)^2*(V (d+1+1)-V (d+1)) := by
    have hd' := Finset.mem_range.mp hd
    have he := h (d+1) (by omega) (by
      apply le_trans _ hw
      exact_mod_cast (show d+1 ≤ m by omega))
    simpa only [V,flatStep,Nat.cast_add,Nat.cast_one] using he
  have hs := Finset.sum_le_sum h₁
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,← Finset.mul_sum,
    Finset.sum_range_sub (fun d => V (d+1)),Nat.sub_add_cancel (by omega : 1 ≤ m),
    Nat.cast_sub (by omega),Nat.cast_one] at hs
  have h₂ : 0 ≤ V (0+1) := integral_nonneg fun _ => sq_nonneg _
  have h₃ := mul_nonneg (show 0 ≤ 4*constant*(log n)^2 by have := constant_pos; positivity) h₂
  change (m:ℝ) ≤ 8*constant*(log n)^2*V m
  linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]

end
end KPZ.Delay
