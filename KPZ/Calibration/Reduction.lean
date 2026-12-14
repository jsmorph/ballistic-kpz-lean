module

public import KPZ.Calibration.Growth
public import KPZ.Calibration.KernelTail
public import KPZ.Calibration.KernelExtension

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

private theorem StandardLaw.flat_law_of_pressure {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure)
    (d : ℕ → ℝ) {V C δ : ℝ} (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (ha : Tendsto (fun n : ℕ => d n / beta n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * beta n ^ 3) :
    FlatOnePointLaw := by
  have hs := h.subsequences hν hg hf
  have hb := regular_beta hg (fun _ hz => hs.pressure hg hf hν hz)
  have hv := variance_positive hν (h.limit.finite 2)
  exact flat_law_of_intrinsic beta d ν hgoe hv hV hC hδ
    (fun t _ => beta_pos t) (fun _ ht _ _ htu => beta_mono (zero_lt_one.trans_le ht) htu)
    hb ha hd (h.intrinsic_limit hν hg hf)

theorem StandardLaw.flat_law {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) {m : ℝ≥0 → ℕ} (hx : Crossing m) (hr : RangeControl m)
    (d : ℕ → ℝ) {V C δ : ℝ} (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (ha : Tendsto (fun n : ℕ => d n / beta n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * beta n ^ 3) :
    FlatOnePointLaw := by
  exact h.flat_law_of_pressure hgoe hν hg (finite_pressure hg hx hr) d hV hC hδ ha hd

theorem StandardLaw.pressure_of_kernel {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ)) (hk : KernelEstimates) :
    BetaGrowth ∧ FinitePressure := by
  obtain ⟨r,hr,hd⟩ := hk.distant (by norm_num : (0 : ℝ) < 1/2)
  have hg := h.beta_growth hν hk.crossing hr hd
  exact ⟨hg,hk.finite_pressure hg⟩

theorem StandardLaw.regular_width {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : KernelEstimates) (hl : RegularLoss) (u : ℝ≥0) (hu : 0 < u) :
    Tendsto (fun t => spatialWidth (u*t) / spatialWidth t) atTop (𝓝 ((u : ℝ)^(2/3 : ℝ))) := by
  obtain ⟨hg,hf⟩ := h.pressure_of_kernel hν hk
  have hs := h.subsequences hν hg hf
  rw [← cubeScale_sq]
  exact hl.spatial_ratio hu (regular_beta hg (fun _ hz => hs.pressure hg hf hν hz) u hu)

theorem StandardLaw.flat_law_of_kernel {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : KernelEstimates)
    (d : ℕ → ℝ) {V C δ : ℝ} (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (ha : Tendsto (fun n : ℕ => d n / beta n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * beta n ^ 3) :
    FlatOnePointLaw := by
  obtain ⟨hg,hf⟩ := h.pressure_of_kernel hν hk
  exact h.flat_law_of_pressure hgoe hν hg hf d hV hC hδ ha hd

theorem StandardLaw.flat_law_of_local {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99)
    (d : ℕ → ℝ) {V C δ : ℝ} (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (ha : Tendsto (fun n : ℕ => d n / beta n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * beta n ^ 3) :
    FlatOnePointLaw := by
  exact h.flat_law_of_kernel hgoe hν hk.estimates_of_fixed d hV hC hδ ha hd

end Calibration

end
end KPZ
