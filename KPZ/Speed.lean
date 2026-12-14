module

public import KPZ.Concatenation
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

def speed : ℝ := ⨆ t : ℝ≥0, mean t / (t : ℝ)

theorem mean_zero : mean 0 = 0 := by
  exact le_antisymm (by simpa using mean_upper 0) (mean_lower 0)

theorem ratio_upper (t : ℝ≥0) : mean t / (t : ℝ) ≤ branching 1 := by
  rcases eq_or_ne t 0 with e|e
  · rw [e]; simp [branching, (Real.exp_pos _).le]
  exact (div_le_iff₀ (NNReal.coe_pos.mpr (pos_of_ne_zero e))).mpr (mean_upper t)

theorem ratio_le_speed (t : ℝ≥0) : mean t / (t : ℝ) ≤ speed := by
  apply le_ciSup _ t
  exact ⟨branching 1, by rintro _ ⟨s,rfl⟩; exact ratio_upper s⟩

theorem speed_lower : 1 ≤ speed := by
  simpa using (show (1 : ℝ) ≤ mean 1 by simpa using mean_lower 1).trans
    (by simpa using ratio_le_speed 1 : mean 1 ≤ speed)

theorem speed_pos : 0 < speed := zero_lt_one.trans_le speed_lower

theorem speed_upper : speed ≤ branching 1 := ciSup_le ratio_upper

theorem mean_le_speed (t : ℝ≥0) : mean t ≤ speed * (t : ℝ) := by
  rcases eq_or_ne t 0 with e|e
  · simp [e,mean_zero]
  exact (div_le_iff₀ (NNReal.coe_pos.mpr (pos_of_ne_zero e))).mp (ratio_le_speed t)

theorem mean_blocks (s : ℝ≥0) (n : ℕ) : (n : ℝ) * mean s ≤ mean (n*s) := by
  induction n with
  | zero => simp [mean_zero]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (add_le_add_left ih _).trans (mean_superadditive _ _)

theorem mean_ratio_approx {a : ℝ} (ha : a < speed) :
    ∃ s : ℝ≥0, 0 < s ∧ a < mean s / (s : ℝ) := by
  obtain ⟨b,⟨s,rfl⟩,hb⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (fun t : ℝ≥0 => mean t / (t : ℝ))) ha
  rcases eq_or_ne s 0 with e|e
  · refine ⟨1,one_pos,?_⟩
    have h : (1 : ℝ) ≤ mean 1 := by simpa using mean_lower 1
    simp [e] at hb
    simpa using hb.trans_le (zero_le_one.trans h)
  exact ⟨s,pos_of_ne_zero e,hb⟩

theorem block_time {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) :
    (⌊t/s⌋₊ : ℝ≥0) * s ≤ t :=
  (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))

theorem block_ratio {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun t : ℝ≥0 => (⌊t/s⌋₊ : ℝ) * mean s / (t : ℝ)) atTop
      (𝓝 (mean s / (s : ℝ))) := by
  have h : Tendsto (fun t : ℝ≥0 => (t : ℝ) / (s : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (NNReal.coe_pos.mpr hs)
  have hlim := (tendsto_nat_floor_div_atTop (R := ℝ)).comp h
  have hh := hlim.mul_const (mean s / (s : ℝ))
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have hf : ⌊((t/s : ℝ≥0) : ℝ)⌋₊ = ⌊t/s⌋₊ := by
    apply eq_of_forall_le_iff
    intro k
    rw [Nat.le_floor_iff (by positivity),Nat.le_floor_iff (by positivity),← NNReal.coe_natCast,
      NNReal.coe_le_coe]
  simp only [Function.comp_apply, ← NNReal.coe_div, hf]
  rw [NNReal.coe_div]
  have := NNReal.coe_pos.mpr hs
  have := NNReal.coe_pos.mpr ht
  field_simp

theorem mean_speed :
    Tendsto (fun t : ℝ≥0 => mean t / (t : ℝ)) atTop (𝓝 speed) := by
  refine tendsto_order.mpr ⟨?_, fun a ha => Eventually.of_forall fun t =>
    (ratio_le_speed t).trans_lt ha⟩
  intro a ha
  obtain ⟨s,hs,h⟩ := mean_ratio_approx ha
  filter_upwards [(block_ratio hs).eventually (lt_mem_nhds h)] with t ht
  exact ht.trans_le (div_le_div_of_nonneg_right
    ((mean_blocks s _).trans (mean_mono (block_time hs t))) t.coe_nonneg)

end
end KPZ
