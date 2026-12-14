module

public import KPZ.Calibration.Standard
public import KPZ.Calibration.FinitePressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

theorem StandardLaw.flat_law {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) {m : ℝ≥0 → ℕ} (hx : Crossing m) (hr : RangeControl m)
    (d : ℕ → ℝ) {V C δ : ℝ} (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (ha : Tendsto (fun n : ℕ => d n / beta n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * beta n ^ 3) :
    FlatOnePointLaw := by
  have hf := finite_pressure hg hx hr
  have hs := h.subsequences hν hg hf
  have hb := regular_beta hg (fun _ hz => hs.pressure hg hf hν hz)
  have hv := variance_positive hν (h.limit.finite 2)
  exact flat_law_of_intrinsic beta d ν hgoe hv hV hC hδ
    (fun t _ => beta_pos t) (fun _ ht _ _ htu => beta_mono (zero_lt_one.trans_le ht) htu)
    hb ha hd (h.intrinsic_limit hν hg hf)

end Calibration

end
end KPZ
