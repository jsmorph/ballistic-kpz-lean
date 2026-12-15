module

public import KPZ.HeightMoments.Append

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact Barrier PressureBlocks.Dyad Real

variable {n : ℕ}

def scaled (ω : Sample n) := integerCost ω / beta n

@[fun_prop] theorem measurable_scaled : Measurable (scaled (n := n)) :=
  measurable_integerCost.div_const _

theorem scaled_bounds (ω : Sample n) : 0 ≤ scaled ω ∧ scaled ω ≤ speed*n :=
  ⟨div_nonneg (integer_bounds ω).1 (beta_pos _).le,
    (div_le_self (integer_bounds ω).1 (beta_one_le n)).trans (integer_bounds ω).2⟩

theorem scaled_square_integrable (n : ℕ) :
    Integrable (fun ω => scaled ω ^ 2) (grid 1 n) := by
  apply (integrable_const ((speed*n)^2)).mono' (measurable_scaled.pow_const 2).aestronglyMeasurable
  filter_upwards with ω
  rw [norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (scaled_bounds ω).1 (scaled_bounds ω).2 2

theorem scaled_square :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (∫ ω, scaled ω ^ 2 ∂grid 1 n) ≤ C := by
  obtain ⟨R⟩ := Centered.regime_exists
  obtain ⟨M,hM,h⟩ := R.A.cost_norm (p := 2) (by norm_num) (by norm_num)
  obtain ⟨I,hI⟩ := eventually_atTop.mp (h.and R.envelope)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (Centered.dyadic_time I))
  let A := M*(2*R.K)
  have hK := zero_lt_one.trans_le R.hK
  have hA : 0 < A := by unfold A;positivity
  refine ⟨max (A^2) ((speed*N)^2),by positivity,fun n => ?_⟩
  rcases le_total N n with hn|hn
  · obtain ⟨i,hi,h₁,h₂⟩ := hN n hn
    rw [NNReal.coe_natCast] at h₁ h₂
    have hn' : n ≤ duration (i+1) := by
      rw [← Nat.cast_le (α := ℝ),cast_duration,pow_succ']
      exact h₂
    have hh := (hI (i+1) (Nat.le_succ_of_le hi)).1 n (by rw [pow_succ];linarith only [h₁])
      hn' 0 (by
        have hρ := R.A.rho
        have ha := angle_pos R.α (i+1)
        rw [Int.cast_zero,abs_zero]
        positivity)
    have hb := beta_mono (by positivity : 0 < (2:ℝ≥0)^i)
      (show (2:ℝ≥0)^i ≤ n by exact_mod_cast h₁)
    have ha : M*amplitude R.α (i+1) ≤ A*beta n := by
      unfold A
      rw [mul_assoc M,mul_assoc 2]
      exact mul_le_mul_of_nonneg_left ((slow_growth (R.A.half.trans (by norm_num)) i).trans
        (mul_le_mul_of_nonneg_left ((hI i hi).2.trans
          (mul_le_mul_of_nonneg_left hb hK.le)) (by norm_num))) hM.le
    have hi := (abs_le.mp ((hh.mul (r := 1) hh).mean le_rfl)).2
    simp only [Pi.mul_apply,← sq] at hi
    apply le_trans _ (le_max_left _ _)
    simp only [scaled,div_pow,integral_div]
    rw [div_le_iff₀ (pow_pos (beta_pos _) 2),← mul_pow]
    exact hi.trans (pow_le_pow_left₀ (mul_pos hM (amplitude_pos _ _)).le ha 2)
  · apply le_trans _ (le_max_right _ _)
    apply le_trans (integral_mono (scaled_square_integrable n)
      (integrable_const ((speed*N)^2)) ?_)
    · simp
    intro ω
    exact pow_le_pow_left₀ (scaled_bounds ω).1 ((scaled_bounds ω).2.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) speed_pos.le)) 2

end
end KPZ.HeightMoments
