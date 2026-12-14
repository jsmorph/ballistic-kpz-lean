module

public import KPZ.Tests.Tilt

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def tick (c : Setup) : ℝ := c.f.layers*(tau c.Λ:ℝ)

def pace (c : Setup) : ℝ := c.f.drift/tick c

def penalty (c : Setup) (u : ℝ) : ℝ := tick c/c.β * Penalty.deficit c.Λ (pace c*u)

theorem tick_pos (c : Setup) : 0 < tick c :=
  mul_pos (Nat.cast_pos.mpr c.layers) (tau_real_pos c.valid)

theorem pace_pos (c : Setup) : 0 < pace c :=
  div_pos (Int.cast_pos.mpr c.drift) (tick_pos c)

theorem padding_pos (c : Setup) : 0 < padding c := by unfold padding; positivity

theorem span_pos (c : Setup) (t : ℕ) : 0 < span c t := by
  have := padding_pos c
  unfold span
  positivity

theorem span_top (c : Setup) {t : ℕ} (ht : 0 < t) :
    Tendsto (fun m => span c (t*m)) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun m => ?_) tendsto_id
  exact (Nat.le_mul_of_pos_left m ht).trans
    ((Nat.le_mul_of_pos_right (t*m) c.layers).trans (Nat.le_add_right _ _))

theorem fixed_over_m (x : ℝ) : Tendsto (fun m : ℕ => x/m) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul x

theorem span_ratio (c : Setup) (t : ℕ) :
    Tendsto (fun m : ℕ => (span c (t*m):ℝ)*(tau c.Λ:ℝ)/m) atTop (𝓝 (t*tick c)) := by
  have hx := (fixed_over_m (2*padding c*(tau c.Λ:ℝ))).const_add ((t:ℝ)*tick c)
  rw [add_zero] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  unfold span tick
  push_cast
  field_simp

theorem budget_ratio (c : Setup) {t : ℕ} (ht : 0 < t) (p : ℝ) :
    Tendsto (fun m : ℕ => meanTilt c.Λ (span c (t*m)) p/m) atTop
      (𝓝 (V c.Λ p * (t*tick c))) := by
  have hx := ((meanTilt_limit c.valid p).comp (span_top c ht)).mul (span_ratio c t)
  refine hx.congr' (Eventually.of_forall fun m => ?_)
  exact div_mul_div_cancel₀ (mul_pos (Nat.cast_pos.mpr (span_pos c _))
    (tau_real_pos c.valid)).ne'

variable {c : Setup} {P t r : ℕ}

theorem Strategy.tilt_bound (a : Strategy c P t r) (ht : 0 < t) (p : ℝ) :
    p*c.f.drift*a.meanJ + v c.Λ*(t*tick c) ≤
      V c.Λ p*(t*tick c)+c.β*(a.meanQ+a.meanE) := by
  have hl := ((span_ratio c t).const_mul (v c.Λ)).const_add (p*c.f.drift*a.meanJ)
  have hu := ((budget_ratio c ht p).add_const (c.β*(a.meanQ+a.meanE))).add
    (fixed_over_m (padBound c))
  rw [add_zero] at hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h := (a.runs m).finite_bound p
  rw [a.runs_meanJ,a.runs_meanQ,a.runs_meanE] at h
  have h₁ := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  field_simp at h₁ ⊢
  linarith only [h₁]

theorem Strategy.nonnegative (a : Strategy c P t r) (ht : 0 < t) :
    0 ≤ a.meanQ + a.meanE := by
  have h := a.tilt_bound ht 0
  rw [V_zero c.valid,zero_mul,zero_mul,zero_add] at h
  exact nonneg_of_mul_nonneg_right (by linarith only [h]) c.positive

end
end KPZ.Tests
