module

public import KPZ.Speed
public import KPZ.Targets

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem freeMean_nonneg (k : ℕ) : 0 ≤ freeMean k := (free k).meanTime_nonneg

theorem freeMean_multiple (n k : ℕ) : freeMean (n*k) ≤ n * freeMean k := by
  induction n with
  | zero => simpa using freeMean_upper 0
  | succ n ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (freeMean_subadd _ _).trans (add_le_add ih le_rfl)

theorem free_below (t : ℝ≥0) (k : ℕ) {z : ℝ} (hz : z ≤ 0) :
    (clocks t).real {ω | k ≤ seed 0 ω}ᶜ ≤ exp ((exp z - 1)*t - z * freeMean k) := by
  have h := (free_reachable k).late t hz
  unfold Measure.real
  rw [← measure_congr (free_event t k).compl]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal (exp_pos _).le).le

theorem speed_test (t : ℝ≥0) (k : ℕ) {z : ℝ} (hz : z ≤ 0) :
    k * (1 - exp ((exp z - 1)*t - z * freeMean k)) ≤ speed * t := by
  have hp := free_below t k hz
  have hm : MeasurableSet {ω | k ≤ seed 0 ω} := measurableSet_le measurable_const (measurable_seed _)
  rw [probReal_compl_eq_one_sub hm] at hp
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Nat.cast_nonneg (α := ℝ) (seed 0 ω)) (seed_integrable t 0) (k : ℝ)
  simp only [Nat.cast_le] at h
  apply le_trans _ (h.trans (mean_le_speed t))
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem free_speed (k : ℕ) : (k : ℝ) / speed ≤ freeMean k := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := freeMean k + ε
  have ha : 0 < a := add_pos_of_nonneg_of_pos (freeMean_nonneg k) hε
  obtain ⟨z,hz,hz'⟩ := Target.late_exponent (freeMean_nonneg k) hε (le_refl a)
  let b := (exp z - 1)*a - z * freeMean k
  have hb : b < 0 := lt_of_le_of_lt hz' (div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hε 2)) (mul_pos (by norm_num) ha))
  have hl := tendsto_exp_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg hb)
  have hl' := (hl.const_sub 1).const_mul (k : ℝ)
  rw [sub_zero,mul_one] at hl'
  rw [div_le_iff₀ speed_pos,mul_comm _ speed]
  apply le_of_tendsto hl'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let t : ℝ≥0 := ⟨n*a,by positivity⟩
  have hm : (exp z - 1)*t - z*freeMean (n*k) ≤ n*b := by
    apply le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonpos_left (freeMean_multiple n k) hz))
    change (exp z - 1)*(n*a) - z*(n * freeMean k) ≤ n*b
    unfold b
    exact le_of_eq (by ring)
  have h := speed_test t (n*k) hz
  rw [Nat.cast_mul,mul_assoc] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (exp_monotone hm)) (Nat.cast_nonneg k))
    (Nat.cast_nonneg n))
  exact h.trans_eq (show speed * (n*a) = n * (speed*a) by ring)

theorem free_upper_mgf (t : ℝ≥0) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    clocks t {ω | k ≤ seed 0 ω} ≤ ENNReal.ofReal (exp ((exp z - 1)*t - z*(k/speed))) := by
  rw [← measure_congr (free_event t k)]
  exact ((free_reachable k).early t hz).trans (ENNReal.ofReal_le_ofReal (exp_monotone
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (free_speed k) hz))))

theorem free_upper (t : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    clocks t {ω | speed*t + u ≤ seed 0 ω} ≤
      ENNReal.ofReal (exp (-(u^2) / (8*speed^2*(t+u)))) := by
  rcases hu.eq_or_lt with h|h
  · rw [← h]
    simpa using (prob_le_one (μ := clocks t) (s := {ω | speed*t + 0 ≤ seed 0 ω}))
  let k := ⌈speed*t + u⌉₊
  have hs := speed_pos
  have hd : 0 < u / speed := div_pos h hs
  have hk : (t : ℝ) + u / speed ≤ k / speed := by
    rw [le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne',mul_comm]
    exact Nat.le_ceil _
  obtain ⟨z,hz,he⟩ := Target.early_exponent t.coe_nonneg hd (le_refl ((t : ℝ) + u/speed))
  apply le_trans _ ((free_upper_mgf t k hz).trans _)
  · exact measure_mono fun _ hw => Nat.ceil_le.mpr hw
  apply ENNReal.ofReal_le_ofReal
  apply exp_monotone
  apply le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hk hz))
  apply le_trans he
  have hu' : u / speed ≤ u := div_le_self hu speed_lower
  rw [div_pow,← neg_div,div_div]
  rw [neg_div,neg_div,neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rw [mul_comm 8,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [t.coe_nonneg]

theorem flat_upper (t : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    clocks t {ω | speed*t + u ≤ height 0 ω} ≤
      ENNReal.ofReal (exp (-(u^2) / (8*speed^2*(t+u)))) := by
  have he := (reverse_clocks t).measure_preimage (s := {ω | speed*t + u ≤ seed 0 ω})
    (measurableSet_le measurable_const (show Measurable (fun ω => (seed 0 ω : ℝ)) by fun_prop)).nullMeasurableSet
  rw [height_reversal]
  exact he.le.trans (free_upper t hu)

end
end KPZ
