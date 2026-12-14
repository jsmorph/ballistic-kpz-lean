module

public import KPZ.Penalty.Rate

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set

variable {Λ m n N : ℕ} {x y : ℤ} {u v a b t r : ℝ}

theorem Fits.repeat (h : Fits u m x a) (ht : 0 ≤ t) (Λ N : ℕ) :
    ∃ (j : ℕ) (z : ℤ), z.natAbs ≤ j ∧ |t*N*u-z|+j ≤ t*N ∧
      t*(a*shiftedMean Λ m x)*N ≤ shiftedMean Λ j z + shiftedMean Λ m x := by
  let k := ⌊t*N*a⌋₊
  have ht' : 0 ≤ t*N := mul_nonneg ht (Nat.cast_nonneg N)
  have hl : (k:ℝ) ≤ t*N*a := Nat.floor_le (mul_nonneg ht' h.nonneg)
  have hu : t*N*a < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k*m,k*x,?_,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ h.endpoint
  · have he := reduce_fraction h.endpoint hl (t*N*u)
    rw [show t*N*u-t*N*a*x = t*N*(u-a*x) by ring,abs_mul,abs_of_nonneg ht'] at he
    rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    linarith [mul_le_mul_of_nonneg_left h.room ht']
  · linarith [mul_le_mul_of_nonneg_right hu.le (shifted_bounds Λ m x).1,
      shifted_repeat Λ h.endpoint k]

theorem Fits.sample (h : Fits ((y:ℝ)/N) m x a) (hN : 0 < N) (Λ : ℕ) :
    a*shiftedMean Λ m x ≤ shiftedMean Λ N y / N + shiftedMean Λ m x / N := by
  obtain ⟨j,z,hz,hj,hu⟩ := h.repeat zero_le_one Λ N
  have hp : 0 < (N:ℝ) := by positivity
  rw [one_mul,mul_div_cancel₀ _ hp.ne'] at hj
  have he : (↑(y-z).natAbs:ℝ) = |(y:ℝ)-z| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
  have hm : j+(y-z).natAbs ≤ N := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_add,he,add_comm]
    exact hj
  rw [← add_div,le_div_iff₀ hp]
  rw [one_mul] at hu
  exact hu.trans (add_le_add (shifted_mono Λ hz hm) le_rfl)

theorem Fits.of_duration (hx : x.natAbs ≤ m) (hN : 0 < N) (h : |u*N-x|+m ≤ N) :
    Fits u m x (1/(N:ℝ)) := by
  have hp : 0 < (N:ℝ) := by positivity
  refine ⟨hx,by positivity,?_⟩
  rw [show u-1/(N:ℝ)*x = (u*N-x)/N by field_simp,abs_div,abs_of_pos hp,
    div_mul_eq_mul_div,one_mul,← add_div,div_le_iff₀ hp,one_mul]
  exact h

theorem combine_rate (Λ : ℕ) (h : Fits u m x a) (g : Fits v n y b)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : t+r = 1) :
    t*(a*shiftedMean Λ m x) + r*(b*shiftedMean Λ n y) ≤ rate Λ (t*u+r*v) := by
  have hc := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    (shiftedMean Λ m x + shiftedMean Λ n y)).const_add (rate Λ (t*u+r*v))
  rw [add_zero] at hc
  apply ge_of_tendsto hc
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨i,z,hz,hi,ha⟩ := h.repeat ht Λ N
  obtain ⟨j,w,hw,hj,hb⟩ := g.repeat hr Λ N
  have hk : (z+w).natAbs ≤ i+j := (Int.natAbs_add_le _ _).trans (Nat.add_le_add hz hw)
  have hl : |(t*u+r*v)*N-((z+w:ℤ):ℝ)|+(↑(i+j):ℝ) ≤ N := by
    rw [Nat.cast_add,Int.cast_add,show (t*u+r*v)*N-((z:ℝ)+w) =
      (t*N*u-z) + (r*N*v-w) by ring]
    linarith [abs_add_le (t*N*u-z) (r*N*v-w),congrArg (· * (N:ℝ)) hs]
  have hbound := le_rate Λ (Fits.of_duration hk hN hl)
  have hp : 0 < (N:ℝ) := by positivity
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at hbound
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith [shifted_append Λ hz hw]

theorem rate_concave (Λ : ℕ) : ConcaveOn ℝ (Icc (-1) 1) (rate Λ) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv t r ht hr hs
  simp only [smul_eq_mul]
  rw [← le_sub_iff_add_le]
  apply rate_bound (abs_le.mpr hu) ht
  intro m x a h
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  apply rate_bound (abs_le.mpr hv) hr
  intro n y b g
  rw [le_sub_iff_add_le,add_comm]
  exact combine_rate Λ h g ht hr hs

theorem rate_continuousAt (Λ : ℕ) (hu : |u| < 1) : ContinuousAt (rate Λ) u :=
  (rate_concave Λ).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds (by rw [interior_Icc]; exact abs_lt.mp hu))

end
end KPZ.Penalty
