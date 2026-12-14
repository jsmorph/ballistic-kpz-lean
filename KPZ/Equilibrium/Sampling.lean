module

public import KPZ.Equilibrium.Activity
public import KPZ.Speed
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def gridSize (n : ℕ) := n+1
def gridCount (n : ℕ) := gridSize n * gridSize n
def gridTime (n k : ℕ) : ℝ≥0 := k / (gridSize n : ℝ≥0)
def gridCeil (n : ℕ) (t : ℝ≥0) := ⌈(t : ℝ) * gridSize n⌉₊
def rounded (n : ℕ) (t : ℝ≥0) := gridTime n (gridCeil n t)

theorem gridSize_pos (n : ℕ) : 0 < gridSize n := Nat.succ_pos _
theorem gridCount_pos (n : ℕ) : 0 < gridCount n := Nat.mul_pos (gridSize_pos n) (gridSize_pos n)
theorem gridSize_pos_real (n : ℕ) : 0 < (gridSize n : ℝ) := Nat.cast_pos.mpr (gridSize_pos n)

theorem gridTime_coe (n k : ℕ) : (gridTime n k : ℝ) = k / (gridSize n : ℝ) := by simp [gridTime]

theorem gridTime_add (n k m : ℕ) : gridTime n (k+m) = gridTime n k + gridTime n m := by
  simp [gridTime,add_div]

theorem le_rounded (n : ℕ) (t : ℝ≥0) : t ≤ rounded n t := by
  rw [← NNReal.coe_le_coe,rounded,gridTime_coe,le_div_iff₀ (gridSize_pos_real _)]
  exact Nat.le_ceil _

theorem rounded_le (n : ℕ) (t : ℝ≥0) :
    (rounded n t : ℝ) ≤ t + 1 / (gridSize n : ℝ) := by
  have h := gridSize_pos_real n
  rw [rounded,gridTime_coe,div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem gridSize_limit : Tendsto (fun n => (gridSize n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  simp [gridSize]

theorem rounded_limit (t : ℝ≥0) : Tendsto (fun n => (rounded n t : ℝ)) atTop (𝓝 (t : ℝ)) := by
  have h := (gridSize_limit.const_div_atTop 1).const_add (t : ℝ)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => NNReal.coe_le_coe.mpr (le_rounded n t)) (fun n => rounded_le n t)

theorem gridCeil_ratio (t : ℝ≥0) :
    Tendsto (fun n => (gridCeil n t : ℝ) / gridCount n) atTop (𝓝 0) := by
  apply ((rounded_limit t).div_atTop gridSize_limit).congr
  intro n
  rw [rounded,gridTime_coe,gridCount,Nat.cast_mul,div_div]

theorem sum_shift (f : ℕ → ℝ) (N m : ℕ) :
    ∑ k ∈ Finset.range N, (f (m+k) - f k) =
    ∑ j ∈ Finset.range m, (f (N+j) - f j) := by
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have h := Finset.sum_range_add f m N
  rw [Nat.add_comm m N,Finset.sum_range_add] at h
  linarith

def budget (t : ℝ≥0) (n : ℕ) : ℝ :=
  speed * rounded n t * (1 + (gridCeil n t : ℝ) / gridCount n)

theorem budget_limit (t : ℝ≥0) : Tendsto (budget t) atTop (𝓝 (speed * (t : ℝ))) := by
  have h := ((rounded_limit t).const_mul speed).mul ((gridCeil_ratio t).const_add 1)
  rw [add_zero,mul_one] at h
  exact h

theorem budget_bound (n : ℕ) (t : ℝ≥0) :
    (∑ k ∈ Finset.range (gridCount n), (mean (gridTime n k + t) - mean (gridTime n k))) /
      gridCount n ≤ budget t n := by
  let m := gridCeil n t
  let N := gridCount n
  let f (k : ℕ) := mean (gridTime n k)
  have hn := gridSize_pos_real n
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (gridCount_pos n)
  calc
    _ ≤ (∑ k ∈ Finset.range N, (f (m+k) - f k)) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      apply Finset.sum_le_sum
      intro k _
      apply sub_le_sub _ le_rfl
      unfold f
      rw [gridTime_add,add_comm]
      exact mean_mono (add_le_add (le_rounded n t) le_rfl)
    _ ≤ (∑ _ ∈ Finset.range m, speed * ((N+m : ℕ) : ℝ) / gridSize n) / N := by
      rw [sum_shift]
      apply div_le_div_of_nonneg_right _ hN.le
      apply Finset.sum_le_sum
      intro j hj
      apply le_trans (sub_le_self _ (mean_nonneg _))
      apply (mean_le_speed _).trans
      rw [gridTime_coe,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ speed_pos.le
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (Nat.add_le_add_left (Finset.mem_range.mp hj).le N)) hn.le
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,budget,rounded,gridTime_coe]
      rw [Nat.cast_add]
      change m * (speed * ((N : ℝ)+m) / gridSize n) / N =
        speed * (m / (gridSize n : ℝ)) * (1 + (m : ℝ) / N)
      field_simp

def average (n : ℕ) : Measure Profile :=
  (gridCount n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (gridCount n), flatLaw (gridTime n k)

instance (n : ℕ) : IsProbabilityMeasure (average n) := by
  constructor
  have h : (gridCount n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (gridCount_pos n).ne'
  simp [average,smul_apply,sum_apply,ENNReal.inv_mul_cancel h]

def sample (n : ℕ) : ProbabilityMeasure Profile := ⟨average n,inferInstance⟩

theorem average_integrable (n : ℕ) {f : Profile → ℝ}
    (hf : ∀ s, Integrable f (flatLaw s)) : Integrable f (average n) := by
  have h : (gridCount n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (gridCount_pos n).ne'
  exact (integrable_finsetSum_measure.mpr (fun k _ => hf _)).smul_measure
    (ENNReal.inv_ne_top.mpr h)

theorem average_integral (n : ℕ) {f : Profile → ℝ} (hf : ∀ s, Integrable f (flatLaw s)) :
    (∫ y, f y ∂average n) =
      (∑ k ∈ Finset.range (gridCount n), ∫ y, f y ∂flatLaw (gridTime n k)) / gridCount n := by
  rw [average,integral_smul_measure,integral_finsetSum_measure (fun k _ => hf _),
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem average_slope (n : ℕ) (i : ℤ) :
    Integrable (fun y => (y i : ℝ)) (average n) ∧
      Real.exp (-1) * (∫ y, |(y i : ℝ)| ∂average n) ≤ 2 * budget 1 n := by
  refine ⟨average_integrable n (fun s => (flat_slope_bound s i).1),?_⟩
  rw [average_integral n (fun s => (flat_slope_bound s i).1.abs),← mul_div_assoc,Finset.mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (budget_bound n 1) (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ =>
    (flat_slope_bound (gridTime n k) i).2) (Nat.cast_nonneg _)

theorem average_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n i, (∫ y, |(y i : ℝ)| ∂average n) ≤ C := by
  obtain ⟨M,hM⟩ := (budget_limit 1).bddAbove_range
  have hp := Real.exp_pos (-1)
  refine ⟨max 1 (2*M / Real.exp (-1)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n i
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ hp,mul_comm]
  exact (average_slope n i).2.trans
    (mul_le_mul_of_nonneg_left (hM ⟨n,rfl⟩) (by norm_num))

end
end KPZ.Equilibrium
