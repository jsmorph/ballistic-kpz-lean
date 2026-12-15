module

public import KPZ.MarkedRows.Coupling

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

namespace Coupling

theorem value_fourth (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ≥0, 1 ≤ s →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (F : Ω → Sample n),
      MeasurePreserving F μ (grid s n) →
      Integrable (fun ω => value s (F ω)^4) μ ∧ (∫ ω, value s (F ω)^4 ∂μ) ≤ K := by
  obtain ⟨C,hC,h⟩ := HeightMoments.absolute_moments 4
  refine ⟨C*n^4,by positivity,?_⟩
  intro s hs Ω _ μ F hF
  have h₀ : (1:ℝ≥0) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ n*s := one_le_mul_of_one_le_of_one_le h₀ hs
  have hβ : beta (n*s) ≤ n * beta s := by
    simpa using beta_scale_upper (zero_lt_one.trans_le hs) h₀
  obtain ⟨hi,hj⟩ := h _ ht _ HeightMoments.vertical_range
  let V (ν : Slice) := |HeightMoments.vertical ν - speed*((n:ℝ≥0)*s:ℝ≥0)|^4
  have hm : Measurable V := by
    have := HeightMoments.vertical_range.measurable
    unfold V
    fun_prop
  have hp := (first_measure s (le_refl n)).comp hF
  have he (ω : Ω) : value s (F ω)^4 = V (slab 0 n (F ω))/beta s^4 := by
    unfold V
    rw [value,div_pow,HeightMoments.vertical,abs_sub_comm,Even.pow_abs (by decide : Even 4)]
    rfl
  simp_rw [he]
  refine ⟨(hp.integrable_comp_of_integrable hi).div_const _,?_⟩
  have h_eq := integral_preserving hp hm
  simp only [Function.comp_apply] at h_eq
  rw [integral_div,h_eq,div_le_iff₀ (pow_pos (beta_pos _) _)]
  exact hj.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (beta_pos _).le hβ 4)
    hC.le).trans_eq (by rw [mul_pow,mul_assoc]))

end Coupling

end
end KPZ.MarkedRows
