module

public import KPZ.Turns.Excess

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

def rate (θ : ℝ) (i j : ℤ) := factor (θ*((j:ℝ)-i))

def Tight (n : ℕ) (w : ℤ) (z θ b : ℝ) :=
  ∀ (D : Box) (i : ℤ), (∑' j, rate θ i j * meanFixed D n z (cell w i) (cell w j)) ≤ factor b

namespace Tight

variable {n m k : ℕ} {w : ℤ} {z θ b c p : ℝ}

theorem append (h : Tight n w z θ b) (h' : Tight m w z θ c) (hw : 0 < w) (hz : 0 ≤ z) :
    Tight (n+m) w z θ (b+c) := by
  intro D i
  let f (a : ℕ) (i j : ℤ) := rate θ i j * meanFixed D a z (cell w i) (cell w j)
  apply le_trans (b := ∑' j, ∑' l, f n i l * f m l j)
  · apply tsum_le_tsum
    intro j
    apply (mul_le_mul_right (meanFixed_append hw hz D n m i j) _).trans
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro l
    simp only [f,rate]
    rw [mul_mul_mul_comm (factor _) _ (factor _),← factor_add]
    exact mul_le_mul_left (factor_mono (by linarith)) _
  rw [tsum_comm,factor_add]
  apply le_trans _ (mul_le_mul_left (h D i) _)
  rw [← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro l
  dsimp only
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (h' D l) _

theorem iterate (h : Tight n w z θ b) (hw : 0 < w) (hz : 0 ≤ z) (hk : 0 < k) :
    Tight (k*n) w z θ (k*b) := by
  induction k,hk using Nat.le_induction with
  | base => simpa using h
  | succ k hk ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ih.append h hw hz

theorem loose (h : Tight n w z θ b) : RowBound n w z θ (θ+b) := by
  intro D i
  rw [factor_add]
  apply le_trans _ (mul_le_mul_right (h D i) _)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only [rate,bill]
  rw [← mul_assoc,← factor_add]
  exact mul_le_mul_left (factor_mono (by linarith)) _

theorem speed_bound (h : Tight n w z (z*p*w) b) (hw : 0 < w) (hn : 0 < n)
    (hz : 0 ≤ z) (hp : 0 ≤ p) :
    z*n*tiltSpeed p ≤ z*speed*n+b := by
  by_contra! hh
  have he := sub_pos.mpr hh
  obtain ⟨k,hk⟩ := exists_nat_gt (z*p*w/(z*n*tiltSpeed p-(z*speed*n+b)))
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  have hs := (h.iterate hw hz hk').loose.speed_bound hw (Nat.mul_pos hk' hn) hz hp
  rw [Nat.cast_mul] at hs
  linarith only [hs,(div_lt_iff₀ he).mp hk]

end Tight

end
end KPZ.Turns
