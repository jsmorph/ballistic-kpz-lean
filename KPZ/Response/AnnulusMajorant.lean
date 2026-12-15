module

public import KPZ.Response.AnnulusHop

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

def offset (k j : ℕ) : ℤ := ↑k - ↑j

def majorant (k j : ℕ) : ℝ := 2^(offset k j).natAbs

def tilt (p Y : ℝ) (k j : ℕ) :=
  Y * exp (log 2 / p * (offset k j).natAbs)

variable {Y p R : ℝ} {i j k m : ℕ}

theorem tilt_ge (hp : 0 < p) (hY : 1 ≤ Y) (k j : ℕ) : 1 ≤ tilt p Y k j :=
  one_le_mul_of_one_le_of_one_le hY (one_le_exp_iff.mpr
    (mul_nonneg (div_nonneg (log_nonneg (by norm_num)) hp.le) (Nat.cast_nonneg _)))

theorem tilt_power (hp : 0 < p) (hY : 1 ≤ Y) (k j : ℕ) :
    tilt p Y k j ^ p = Y^p * majorant k j := by
  rw [tilt,mul_rpow (zero_le_one.trans hY) (exp_pos _).le,← exp_mul,
    show log 2 / p * ↑(offset k j).natAbs * p = (offset k j).natAbs * log 2 by field_simp,
    exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rfl

theorem majorant_pos (k j : ℕ) : 0 < majorant k j := by unfold majorant; positivity

theorem majorant_neighbor (h : i ≤ k+1) (h' : k ≤ i+1) (j : ℕ) :
    majorant i j ≤ 2*majorant k j := by
  unfold majorant offset
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem majorant_max {V : ℕ → ℝ}
    (hi : i ≤ 3*m) (hb : R < V i/majorant i j)
    (h : ∀ k ≤ 3*m, V k/majorant k j ≤ V i/majorant i j) (hR : 0 ≤ R)
    (hL : V 0 ≤ R * majorant 0 j) (hU : V (3*m) ≤ R * majorant (3*m) j)
    (step : ∀ k, k+1 < 3*m →
      V (k+1) ≤ (V k + V (k+2))/8 + R/2 * majorant (k+1) j) :
    False := by
  have hi' := (lt_div_iff₀ (majorant_pos _ _)).mp hb
  have hv : 0 < V i := lt_of_le_of_lt (mul_nonneg hR (majorant_pos _ _).le) hi'
  have hh (k : ℕ) (hk : k ≤ 3*m) (h₁ : k ≤ i+1) (h₂ : i ≤ k+1) : V k ≤ 2*V i := by
    apply le_of_mul_le_mul_right _ (majorant_pos i j)
    have h₃ := (div_le_div_iff₀ (majorant_pos _ _) (majorant_pos _ _)).mp (h k hk)
    linarith only [h₃,mul_le_mul_of_nonneg_left (majorant_neighbor h₁ h₂ j) hv.le]
  rcases hi.eq_or_lt with hi|hi
  · subst i
    exact hi'.not_ge hU
  cases i with
  | zero => exact hi'.not_ge hL
  | succ k =>
    linarith only [hi',step k hi,hh k (by omega) (by omega) (by omega),
      hh (k+2) (by omega) (by omega) (by omega)]

theorem geometric_bound {V : ℕ → ℝ} (hj : m ≤ j) (hj' : j ≤ 2*m)
    (hR : 1 ≤ R) (hL : V 0 ≤ 2^m) (hU : V (3*m) ≤ 2^m)
    (step : ∀ k, k+1 < 3*m →
      V (k+1) ≤ (V k + V (k+2))/8 + R/2 * majorant (k+1) j) :
    V j ≤ R := by
  have hj₀ : j ∈ Finset.range (3*m+1) := Finset.mem_range.mpr (by omega)
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image _ (fun i => V i/majorant i j) ⟨j,hj₀⟩
  have h₁ : V j ≤ V i/majorant i j := by simpa [majorant,offset] using h j hj₀
  apply h₁.trans
  by_contra! hb
  have h₂ (k : ℕ) (hk : m ≤ (offset k j).natAbs) : (2:ℝ)^m ≤ R*majorant k j :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
      (le_mul_of_one_le_left (majorant_pos k j).le hR)
  exact majorant_max (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hb
    (fun k hk => h k (Finset.mem_range.mpr (by omega))) (zero_le_one.trans hR)
    (hL.trans (h₂ _ (by unfold offset; omega))) (hU.trans (h₂ _ (by unfold offset; omega))) step

end Annulus

end Coordinates

end Response

end
end KPZ
