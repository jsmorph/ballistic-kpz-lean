module

public import KPZ.Response.BandEstimate
public import KPZ.Response.BandCondition
public import KPZ.Response.BandScale

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration Fields

abbrev Shift := ↥(window 0 3)

def column (c : ℤ) (R : ℕ) (i : Shift) := c + i.val * R

variable {c : ℤ} {R : ℕ}

theorem shift_bounds (i : Shift) : -3 ≤ i.val ∧ i.val ≤ 3 := by
  have h := mem_window.mp i.property
  omega

theorem column_subset (c : ℤ) (R : ℕ) (i : Shift) :
    window (column c R i) R ⊆ window c (4*R) := by
  intro x hx
  rw [mem_window,column] at hx
  rw [mem_window]
  have h₁ := mul_le_mul_of_nonneg_right (shift_bounds i).1 (Int.natCast_nonneg R)
  have h₂ := mul_le_mul_of_nonneg_right (shift_bounds i).2 (Int.natCast_nonneg R)
  omega

theorem inner_subset (c : ℤ) (R : ℕ) : window c R ⊆ window c (4*R) := by
  intro x hx
  rw [mem_window] at hx ⊢
  omega

theorem outer_bound {W : ℝ} (hW : 0 ≤ W) (c : ℤ) {x : ℤ}
    (hx : x ∈ window c (4*⌊W⌋₊)) : |(x:ℝ)-c| ≤ 4*W := by
  have h : ((x-c).natAbs:ℝ) ≤ ((4*⌊W⌋₊:ℕ):ℝ) := Nat.cast_le.mpr (mem_window.mp hx)
  simp at h
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hW) (by norm_num))

theorem uniform_loops :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ R : ℕ, K*spatialWidth s ≤ R →
      ∀ (u : ℝ) (c : ℤ) (k : ℕ), exp (-(C*k)) ≤
        law.real (high u (row u s k) (window c R) (k*beta s)) := by
  have hK := local_of_growth angular_contraction Centered.tail beta_growth
    (by norm_num : (0.99:ℝ) < 1)
  obtain ⟨p,K,hp,hk,h⟩ := Force.local_gain angular_contraction beta_growth hK
    (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)
  refine ⟨1+|log p|,K,by positivity,hk,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with s hs hs' R hR u c k
  have he := hs 0 R (by simpa using (spatialWidth_pos hs').le) hR c
  rw [one_mul] at he
  refine le_trans ?_ (high_repeated (by simp : c ∈ window c R) hp.le he u k)
  have h₀ : -(1+|log p|) ≤ log p := by linarith [neg_le_abs (log p)]
  rw [← exp_log hp,log_exp,← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) k)]

theorem small_high {m ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 2*m ≤ H ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ (u v : ℝ), u ≤ v → v ≤ u+t → ∀ c : ℤ,
      law.real (high u v (window c ⌊spatialWidth t⌋₊) (H*beta t)) ≤ ε := by
  obtain ⟨C,p,_,_,hh⟩ := high_bound (by norm_num : (0:ℝ) ≤ 1)
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he
  obtain ⟨r,hr,ht⟩ := ((eventually_ge_atTop 1).and (he.eventually_lt_const hε)).exists
  let H := max (2*m) (2*C*r^p)
  refine ⟨H,le_max_left _ _,?_⟩
  intro t hs u v hu hv c
  have hw := spatialWidth_pos (zero_lt_one.trans_le hs)
  have hf : (⌊spatialWidth t⌋₊:ℝ) ≤ 1*spatialWidth t := by
    rw [one_mul]
    exact Nat.floor_le hw.le
  have hg := mul_le_mul_of_nonneg_right (le_max_right (2*m) (2*C*r^p)) (beta_pos t).le
  exact (measureReal_mono (high_antitone u v _ hg)).trans ((hh t hs r hr u v hu hv c _ hf).trans ht.le)

end Band

end Coordinates

end Response

end
end KPZ
