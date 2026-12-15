module

public import KPZ.ReferenceCompact.Upper
public import KPZ.ReferenceShape.Point

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}

theorem Window.cost (h : Window K X m j) (d₀ : Direction m j) :
    -(8*K^5*X) ≤ d₀.center := by
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  rw [center_eq,neg_le_neg_iff]
  have h₁ : d₀.scale ≤ 2*K*X^3 := by linarith only [d₀.small,h.short]
  have h₂ : (1-2*d₀.rate.val)^2 ≤ (2*(K^2/X))^2 := by
    rw [show (1-2*d₀.rate.val)^2 = (2*|d₀.rate.val-1/2|)^2 by rw [mul_pow,sq_abs];ring]
    gcongr
    exact h.drift d₀
  apply (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp;norm_num)

theorem Window.point_bound (h : Window K X m j) (hu : 1 ≤ u) :
    Except field (24*exp (-u)) (fun z => |Reference.point z 0 m j| ≤ margin K*u^3*X) := by
  have hx := zero_lt_one.trans_le h.unit
  have hk := zero_lt_one.trans_le h.big
  have hv := zero_lt_one.trans_le hu
  have hm := margin_pos h.big
  have hp := exp_pos (-u)
  rcases le_total (K*u/X) (1/4096) with hs|hs
  · obtain ⟨T,_,he,hb⟩ := h.orientation hu hs
    have h₁ : K^3*u^2*X ≤ K^6*u^3*X := by gcongr <;> first | exact h.big | decide
    have h₂ : K^5*X ≤ K^6*u^3*X := by
      conv_lhs => rw [← mul_one (K^5)]
      gcongr <;> first | exact h.big | decide | exact one_le_pow₀ hu
    have h₃ : 0 ≤ K^6*u^3*X := by positivity
    apply (T.point.mono (mul_le_mul_of_nonneg_left he (by norm_num))).imp
    rintro z ⟨ha,hc⟩
    unfold margin
    rw [abs_le]
    constructor
    · linarith only [ha,h.cost T.toDirection,hb,h₁,h₂,h₃]
    linarith only [hc,center_le T.toDirection,hb,h₁,h₃]
  refine ((h.large hu hs).mono (by linarith only [hp] : 2*exp (-u) ≤ 24*exp (-u))).imp
    fun z hz => hz.trans ?_
  apply le_trans _ (le_mul_of_one_le_right (by positivity) h.unit)
  exact half_le_self (by positivity)

end
end KPZ.ReferenceCompact
