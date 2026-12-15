module

public import KPZ.MarkedRows.Partition

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {u b : ℝ} {n : ℕ}

def variation (n : ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ i : Fin n, |(z (i.val+1):ℝ) - z i.val|

theorem variation_nonneg (n : ℕ) (z : ℕ → ℤ) : 0 ≤ variation n z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

def count (u : ℝ) (Y : Table n) (z : ℕ → ℤ) : ℝ :=
  ∑ i : Fin n, hit u (Y i (z i.val))

theorem partition_skip (u b : ℝ) (Y : Table (n+1)) (x : ℤ) :
    log (partition u b (tail Y) x) ≤ log (partition u b Y x) := by
  apply log_le_log (zero_lt_one.trans_le (partition_lower _ _ _ _))
  rw [partition]
  exact le_add_of_nonneg_right <| tsum_nonneg fun z =>
    mul_nonneg (jump_pos _ _ _).le (mul_nonneg (hit_mem _ _).1
      (zero_le_one.trans (partition_lower _ _ _ _)))

theorem partition_visit (hb : 0 < b) (hb' : b ≤ 1)
    {Y : Table (n+1)} {y : ℤ} (h : u < Y 0 y) (x : ℤ) :
    1-b*|(y:ℝ)-x| + log (partition u b (tail Y) y) ≤ log (partition u b Y x) := by
  have h₁ := (partition_summable hb hb' u Y x).le_tsum y fun z _ =>
    mul_nonneg (jump_pos _ _ _).le (mul_nonneg (hit_mem _ _).1
      (zero_le_one.trans (partition_lower _ _ _ _)))
  rw [hit,ite_eq_left h,one_mul] at h₁
  have h₂ : jump b x y * partition u b (tail Y) y ≤ partition u b Y x := by
    rw [partition]
    exact le_add_of_nonneg_of_le (zero_le_one.trans (partition_lower _ _ _ _)) h₁
  have hp := zero_lt_one.trans_le (partition_lower u b (tail Y) y)
  have h₃ := log_le_log (mul_pos (jump_pos _ _ _) hp) h₂
  rwa [log_mul (jump_pos _ _ _).ne' hp.ne',jump,log_exp] at h₃

theorem visits (hb : 0 < b) (hb' : b ≤ 1) (u : ℝ)
    (Y : Table n) (x : ℤ) (z : ℕ → ℤ) :
    count u Y z ≤ log (partition u b Y x) + b*(|(z 0:ℝ)-x|+variation n z) := by
  induction n generalizing x z with
  | zero =>
    simp only [count,partition,log_one,variation,Finset.univ_eq_empty,Finset.sum_empty,
      zero_add,add_zero]
    exact mul_nonneg hb.le (abs_nonneg _)
  | succ n ih =>
    let w (k : ℕ) := z (k+1)
    have hc : count u Y z = hit u (Y 0 (z 0)) + count u (tail Y) w :=
      Fin.sum_univ_succ _
    have hv : variation (n+1) z = |(w 0:ℝ)-z 0| + variation n w :=
      Fin.sum_univ_succ _
    rw [hc,hv]
    by_cases h : u < Y 0 (z 0)
    · rw [hit,ite_eq_left h]
      linarith only [ih (tail Y) (z 0) w,partition_visit hb hb' h x]
    rw [hit,ite_eq_right h,zero_add]
    have h₁ := abs_sub_le (w 0:ℝ) (z 0) x
    linarith only [ih (tail Y) x w,partition_skip u b Y x,mul_le_mul_of_nonneg_left h₁ hb.le]

end
end KPZ.MarkedRows
