module

public import KPZ.Intrinsic.Estimates

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

open Comparison.Endpoint

variable {w a B D L δ : ℝ} {i j : Vertex} {s t : ℝ≥0}

open Response

variable {q : ℝ≥0∞} {R : ℝ}

theorem grid_bound (hp : 1 ≤ p) (h : Bounds D C (ENNReal.ofReal p)) (hC : 0 < C)
    (hu : Units n w a B) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hr : ∀ s : ℝ≥0, 1 ≤ s → s ≤ n → beta s ≤ R*((s:ℝ)/n)^α*beta n)
    (hα : 0 < α) (hk : ∀ i, Near K n w i → InRange n D i) :
    OnGrid K n w a p α (max (C*B) (2*C*R*B^α*B)) := by
  refine ⟨hu.time,hu.width,?_,?_⟩
  · intro i hi
    apply rescale hu.amplitude (h.point (hk i hi))
    apply (mul_le_mul_of_nonneg_left hu.lower hC.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu.amplitude.le
  intro i j hi hj
  rw [value,value,← smul_sub]
  apply rescale hu.amplitude (decay_bound h (ENNReal.one_le_ofReal.mpr hp) hC hu hB hR hr hα
    (hk i hi) (hk j hj))
  have hb := zero_lt_one.trans_le hB
  have h₁ := zero_lt_one.trans_le hR
  apply (mul_le_mul_of_nonneg_left hu.lower (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hu.amplitude.le)
  exact le_of_eq (by ring)

theorem Scaled.moments (hu : Scaled W A) (hc : Fields.CenteredTail) (hs : SuperlinearLoss) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ p : ℝ, 1 ≤ p → GridMoments W A p α := by
  obtain ⟨B,hB,hu⟩ := hu
  obtain ⟨α,R,hα,hα',hR,hr⟩ := short_growth
  have hh : Hypotheses := ⟨angular_contraction,hc,beta_growth,hs⟩
  refine ⟨α,hα,hα',?_⟩
  intro p hp K hk hn
  obtain ⟨D,hD,hd⟩ := uniform_range hk hn B
  obtain ⟨C,hC,h⟩ := norm_bounds hh hD (ENNReal.one_le_ofReal.mpr hp) ENNReal.ofReal_ne_top
  have hb := zero_lt_one.trans_le hB
  refine ⟨max (C*B) (2*C*(max 1 R)*B^α*B),by positivity,?_⟩
  filter_upwards [hu,hd] with n hn hd'
  refine grid_bound hp h hC hn hB (le_max_left _ R) ?_ hα (hd' hn)
  intro s hs hsn
  apply (hr s n hs hsn).trans
  rw [NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (zero_le_one.trans (beta_one_le n))

theorem Scaled.tight (hu : Scaled W A) (hc : Fields.CenteredTail) (hs : SuperlinearLoss) :
    IsTightMeasureSet (range fun n => (law n (W n) (A n) : Measure Passage)) := by
  obtain ⟨α,ha,ha',h⟩ := hu.moments hc hs
  let p := 1 + 4/α
  have hp : 1 ≤ p := le_add_of_nonneg_right (by positivity)
  apply (h p hp).tight hp ha ha'
  rw [show p = 1+4/α from rfl,mul_add,mul_one,mul_div_cancel₀ _ ha.ne']
  linarith

/-- Compact-open tightness at the pressure scale in Theorem 19.4. -/
theorem tight (hc : Fields.CenteredTail) (hs : SuperlinearLoss) :
    IsTightMeasureSet (range fun n =>
      (law n (spatialWidth n) (beta n) : Measure Passage)) :=
  pressure_scales.tight hc hs

theorem subsequence (hc : Fields.CenteredTail) (hs : SuperlinearLoss) :
    ∃ (ν : FieldLaw) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun j => law (k j) (spatialWidth (k j)) (beta (k j))) atTop (𝓝 ν) :=
  exists_subseq_tendsto_of_tight _ (tight hc hs)

end
end KPZ.Intrinsic
