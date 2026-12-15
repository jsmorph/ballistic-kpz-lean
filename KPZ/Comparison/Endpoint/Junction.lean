module

public import KPZ.Comparison.Endpoint.Passage

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {h v S T' : ℝ≥0} {a' R L : ℝ} {x' : ℤ} {ρ : Timeline}
  {d d' : ℝ} {y' : ℤ}

theorem OnScale.mono (h : OnScale D a d x y) (ha : a < d) (he : D ≤ H) :
    OnScale H a d x y :=
  le_trans h (mul_le_mul_of_nonneg_right he (spatialWidth_pos (span_pos ha)).le)

theorem OnScale.mix (h : OnScale D a d x y) (ha : a < d) (ha' : |a-a'| ≤ t)
    (ht : 0 < t) (hu : 2*t ≤ duration a d) (hx : |(x:ℝ)-x'| ≤ spatialWidth t)
    (hD : 1 ≤ D) :
    a' < d ∧ OnScale (2*D+1) a' d x' y := by
  have he : 2*(t:ℝ) ≤ d-a := by
    rw [← span ha.le]
    exact_mod_cast hu
  have hp := NNReal.coe_pos.mpr ht
  have hh := abs_le.mp ha'
  have ha'' : a' < d := by linarith
  have ht' : t ≤ duration a' d := by rw [← NNReal.coe_le_coe,span ha''.le]; linarith
  have h₁ : duration a d ≤ 2*duration a' d := by
    rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat,span ha''.le,span ha.le]
    linarith
  have h₂ := shorter_width (span_pos ha'') h₁
  refine ⟨ha'',?_⟩
  unfold OnScale at *
  linarith only [h,hx,abs_sub_le (y:ℝ) x x',spatialWidth_mono ht ht',
    mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hD)]

theorem PairBound.mono (h : PairBound a d x y a' d' x' y' E ρ) (he : E ≤ F) :
    PairBound a d x y a' d' x' y' F ρ := le_trans h he

theorem PairBound.transfer (h : PairBound a d x y a' d x' y E ρ)
    (h' : PairBound a' d x' y a' d' x' y' F ρ) :
    PairBound a d x y a' d' x' y' (E+F) ρ :=
  (abs_sub_le _ _ _).trans (add_le_add h h')

theorem Hypotheses.single (hh : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ r : ℝ, 1 ≤ r → ∀ a d : ℝ,
      ∀ x y : ℤ, OnScale D a d x y →
      Except process (C*exp (-r)) (fun ρ => |passage a d x y ρ| ≤ C*r^p*beta (duration a d)) := by
  obtain ⟨C,p,hC,hp,h⟩ := hh.absolute hD
  refine ⟨C,p,hC,hp,?_⟩
  intro r hr a d x y hx
  apply ((h _ r hr false x).pull (clock_law a d)).imp
  exact fun _ hw => hw y hx

theorem Hypotheses.values (hh : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ r : ℝ, 1 ≤ r → ∀ a d : ℝ,
      ∀ x y : ℤ, OnScale D a d x y →
      process.real {ρ | C*beta (duration a d)*r^p < |passage a d x y ρ|} ≤ C*exp (-r) := by
  obtain ⟨C,p,hC,hp,h⟩ := hh.single hD
  refine ⟨C,p,hC,hp,?_⟩
  intro r hr a d x y hx
  simpa only [Except,not_le,mul_right_comm C] using h r hr a d x y hx

theorem adjacent_short (ha : a < d) (ha' : a' < d') (ht : ¬2*h ≤ duration a d)
    (hs : |a-a'| ≤ h) (he : |d-d'| ≤ h) :
    duration a d ≤ 4*h ∧ duration a' d' ≤ 4*h := by
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat,span ha.le] at ht
  rw [← NNReal.coe_le_coe,← NNReal.coe_le_coe (r₁ := duration a' d'),NNReal.coe_mul,
    NNReal.coe_ofNat,span ha.le,span ha'.le]
  constructor <;> linarith [abs_le.mp hs,abs_le.mp he,h.coe_nonneg]

theorem shorter_point (ha : a < d) (hh : 0 < h) (ht : duration a d ≤ 4*h)
    (hr : 1 ≤ r) (hC : 0 < C) (hD : 4*C ≤ D) (hp : p ≤ q)
    (hv : |passage a d x y ρ| ≤ C*r^p*beta (duration a d)) :
    |passage a d x y ρ| ≤ D*r^q*beta h := by
  have h₁ := (beta_mono (span_pos ha) ht).trans
    (beta_scale_upper hh (by norm_num : 1 ≤ (4:ℝ≥0)))
  rw [NNReal.coe_ofNat] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (power_mono hr (by positivity : 0 ≤ 4*C) hD hp)
    (beta_pos h).le
  have h₃ := zero_lt_one.trans_le hr
  linarith only [hv,h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C*r^p)]

end
end KPZ.Comparison.Endpoint
