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

theorem super_blocks {F : ℝ≥0 → ℝ} (hn : ∀ t, 0 ≤ F t)
    (hsuper : ∀ s t, F s + F t ≤ F (s+t)) (s : ℝ≥0) (n : ℕ) : (n : ℝ) * F s ≤ F (n*s) := by
  induction n with
  | zero => simpa using hn 0
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (add_le_add_left ih _).trans (hsuper _ _)

theorem ratio_approx {F : ℝ≥0 → ℝ} (hn : ∀ t, 0 ≤ F t) {a : ℝ} (ha : a < ⨆ t, F t / (t : ℝ)) :
    ∃ s : ℝ≥0, 0 < s ∧ a < F s / (s : ℝ) := by
  obtain ⟨b,⟨s,rfl⟩,hb⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (fun t : ℝ≥0 => F t / (t : ℝ))) ha
  rcases eq_or_ne s 0 with e|e
  · refine ⟨1,one_pos,?_⟩
    simp [e] at hb
    simpa using hb.trans_le (hn 1)
  exact ⟨s,pos_of_ne_zero e,hb⟩

theorem block_time {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) :
    (⌊t/s⌋₊ : ℝ≥0) * s ≤ t :=
  (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))

theorem block_ratio (b : ℝ) {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun t : ℝ≥0 => (⌊t/s⌋₊ : ℝ) * b / (t : ℝ)) atTop
      (𝓝 (b / (s : ℝ))) := by
  have h : Tendsto (fun t : ℝ≥0 => (t : ℝ) / (s : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (NNReal.coe_pos.mpr hs)
  have hlim := (tendsto_nat_floor_div_atTop (R := ℝ)).comp h
  have hh := hlim.mul_const (b / (s : ℝ))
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

theorem super_rate {F : ℝ≥0 → ℝ} (hn : ∀ t, 0 ≤ F t)
    (hsuper : ∀ s t, F s + F t ≤ F (s+t)) {C : ℝ} (hu : ∀ t, F t / (t : ℝ) ≤ C) :
    Tendsto (fun t : ℝ≥0 => F t / (t : ℝ)) atTop (𝓝 (⨆ t, F t / (t : ℝ))) := by
  have hmono : Monotone F := by
    intro s t hst
    have h := hsuper s (t-s)
    rw [add_tsub_cancel_of_le hst] at h
    exact (le_add_of_nonneg_right (hn _)).trans h
  have hb : BddAbove (Set.range fun t => F t / (t : ℝ)) :=
    ⟨C,by rintro _ ⟨s,rfl⟩; exact hu s⟩
  refine tendsto_order.mpr ⟨?_, fun a ha => Eventually.of_forall fun t =>
    (le_ciSup hb t).trans_lt ha⟩
  intro a ha
  obtain ⟨s,hs,h⟩ := ratio_approx hn ha
  filter_upwards [(block_ratio (F s) hs).eventually (lt_mem_nhds h)] with t ht
  exact ht.trans_le (div_le_div_of_nonneg_right
    ((super_blocks hn hsuper s _).trans (hmono (block_time hs t))) t.coe_nonneg)

theorem mean_nonneg (t : ℝ≥0) : 0 ≤ mean t := t.coe_nonneg.trans (mean_lower t)

theorem mean_speed :
    Tendsto (fun t : ℝ≥0 => mean t / (t : ℝ)) atTop (𝓝 speed) :=
  super_rate mean_nonneg mean_superadditive ratio_upper

end
end KPZ
