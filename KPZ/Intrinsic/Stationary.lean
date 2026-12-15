module

public import KPZ.Intrinsic.Limits
public import KPZ.Fields.Moments

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Calibration Equilibrium Intervals Real
open scoped NNReal ENNReal
noncomputable section

variable {ρ : ProbabilityMeasure Profile}

/-- Proposition 20.1 for any stationary slope law of Theorem 6.1. -/
theorem stationary_intrinsic (hρ : StationarySlopes ρ) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u →
      (joint hρ).real {z | ∃ x, Maximizes (-t) 0 x 0 z ∧
        C*u^C*spatialWidth t < |(x:ℝ)|} ≤ C * exp (-u)) ∧
    ∀ D : ℝ, 1 ≤ D → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t →
        MemLp (maxIncrement 0 t D) p (joint hρ) ∧
        MemLp (fun z => H 0 0 z - H (-t) 0 z) p (joint hρ) ∧
        lpNorm (maxIncrement 0 t D) p (joint hρ) +
          lpNorm (fun z => H 0 0 z - H (-t) 0 z) p (joint hρ) ≤ C*beta t := by
  refine ⟨?_, fun _ hD _ hp hfin => stationary_intrinsic_upper hρ angular_contraction
    Centered.tail beta_growth superlinear_loss hD hp hfin⟩
  obtain ⟨A,p,ha,hp,h⟩ :=
    optimizer_tail hρ angular_contraction Centered.tail beta_growth superlinear_loss
  let C := max (max A (A * maxSpeed)) p
  have hA : A ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨C,ha.trans_le hA,fun t ht u hu => ?_⟩
  refine le_trans ?_ ((h t ht 0 u hu).trans (mul_le_mul_of_nonneg_right hA (exp_pos _).le))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro z ⟨x,hx,hy⟩
  refine ⟨x,hx,?_⟩
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hv := maxSpeed_pos
  rw [sub_zero, radius, lt_div_iff₀ (mul_pos hv hw)]
  apply lt_of_le_of_lt _ hy
  rw [show A*u^p*(maxSpeed*spatialWidth t) = A*maxSpeed*u^p*spatialWidth t by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((le_max_right _ _).trans (le_max_left _ _))
    (rpow_le_rpow_of_exponent_le hu (le_max_right _ _))
    (rpow_nonneg (zero_le_one.trans hu) _) (ha.le.trans hA)) hw.le

end
end KPZ.Fields
