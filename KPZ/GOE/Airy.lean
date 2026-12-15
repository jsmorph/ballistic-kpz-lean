module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import RMTFoundations.Airy.Core

@[expose] public section

namespace KPZ.GOE

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

open RMTFoundations.Airy

theorem airy_derivative : deriv airyAiReal 0 = deriv Real.airyAi 0 := by
  rw [deriv_airyAiReal_zero,Real.deriv_airyAi_zero,
    show (4/3:ℝ) = 1/3+1 by norm_num,Real.Gamma_add_one (by norm_num : (1/3:ℝ) ≠ 0),
    show (-4/3:ℝ) = -1/3-1 by norm_num,rpow_sub_one (by norm_num : (3:ℝ) ≠ 0)]
  ring

theorem airy_function : airyAiReal = Real.airyAi := by
  funext x
  have h := Real.eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq
    (fun u => (hasDerivAt_airyAiReal u).differentiableAt)
    (fun u => (hasDerivAt_deriv_airyAiReal u).differentiableAt) deriv_deriv_airyAiReal x
  rw [airy_derivative,airyAiReal_zero,← Real.airyAi_zero] at h
  rw [h,wronskian_airyAi_airyBi,mul_inv_cancel₀ pi_ne_zero,
    mul_comm (airyAi 0) (deriv airyAi 0),sub_self]
  simp

end
end KPZ.GOE
