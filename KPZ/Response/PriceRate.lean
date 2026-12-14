module

public import KPZ.Response.CovarianceTail

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X Y Z : Ω → ℝ} {U V W : Ω' → ℝ} {e ε t A C K : ℝ}

/-- At radius `t^ε W`, the sixth moments of the endpoint heights have size `t^(3ε) A^6`.
Clipping at `t^(2ε) A` gives a power saving in the covariance in the original height units. -/
theorem PricesClose.covariance_rate (h : PricesClose μ X Y Z ν U V W (C * t^(-e) * A))
    (ht : 1 ≤ t) (hA : 0 < A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hε : 0 ≤ ε) (he : 5*ε ≤ e)
    (hX : SixthBound μ X (K * t^(3*ε) * A^6))
    (hY : SixthBound μ Y (K * t^(3*ε) * A^6))
    (hZ : SixthBound μ Z (K * t^(3*ε) * A^6))
    (hU : SixthBound ν U (K * t^(3*ε) * A^6))
    (hV : SixthBound ν V (K * t^(3*ε) * A^6))
    (hW : SixthBound ν W (K * t^(3*ε) * A^6)) :
    |mixedCov μ X Y Z - mixedCov ν U V W| ≤ (384*C + 128*K) * t^(-ε) * A^3 := by
  have ht' : 0 < t := by linarith
  have hH : 0 < A * t^(2*ε) := by positivity
  apply (h.covariance hH hX hY hZ hU hV hW).trans
  rw [add_mul, add_mul]
  apply add_le_add
  · calc
      _ = 384*C * t^(2*ε*(2:ℕ) + -e) * A^3 := by
        rw [Real.rpow_add ht',Real.rpow_mul_natCast ht'.le]
        ring
      _ ≤ _ := by
        gcongr
        norm_num
        linarith
  · calc
      _ = 128*K * t^(3*ε - 2*ε*(3:ℕ)) * A^3 := by
        rw [Real.rpow_sub ht',Real.rpow_mul_natCast ht'.le]
        field_simp
      _ ≤ _ := by
        gcongr
        norm_num
        linarith

end Response

end
end KPZ
