module

public import KPZ.Gain.RowsHidden
public import KPZ.Gain.Priced
public import KPZ.Gain.Saving
public import KPZ.MarkedRows.Changes

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

theorem row_parameters {a C D : ℝ} (ha : 0 < a) (hC : 0 < C) (hD : 0 < D) :
    ∃ (B : ℕ) (ε J : ℝ), 0 < B ∧ 0 < ε ∧ 0 < J ∧
      a/4 + D*(48*C/B+2*ε*(1+3*C)+24*C/J) ≤ a := by
  let z := a/(4*D)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt (48*C/z)
  have hp : 0 < (B:ℝ) := (by positivity : 0 < 48*C/z).trans hB
  have hb := (div_le_iff₀ hp).mpr (by
    rw [mul_comm z]
    exact (div_le_iff₀ hz).mp hB.le : 48*C ≤ z*B)
  refine ⟨B,z/(2*(1+3*C)),24*C/z,by exact_mod_cast hp,by positivity,by positivity,?_⟩
  have h₁ : 2*(z/(2*(1+3*C)))*(1+3*C) = z := by field_simp
  have h₂ : 24*C/(24*C/z) = z := by field_simp
  rw [h₁,h₂]
  have hd : z*(4*D) = a := div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb hD.le,hd]

theorem shift_parameters {B : ℕ} {C D J d : ℝ} (hB : 0 < B)
    (hJ : 0 < J) (hd : 0 < d) :
    ∃ M : ℕ, B ≤ M ∧ J*(d/(2*J)+D*(24*(B+C)/M)) ≤ d := by
  let z := d/(2*J)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨M,hM,h⟩ := ((eventually_ge_atTop B).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (D*(24*(B+C))/z))).exists
  have hp := hB.trans_le hM
  refine ⟨M,hM,?_⟩
  have hh : D*(24*(B+C)/M) ≤ z := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (M:ℝ)),mul_comm z]
    exact (div_le_iff₀ hz).mp h
  have he : z*(2*J) = d := div_mul_cancel₀ _ (by positivity)
  change J*(z+_) ≤ d
  linarith only [he,mul_le_mul_of_nonneg_left hh hJ.le]

end
end KPZ.Gain
