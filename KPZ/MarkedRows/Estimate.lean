module

public import KPZ.MarkedRows.Expectation
public import KPZ.Range.Discrepancy

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

theorem Coupling.changes (ha : 0 < a) :
    ∃ L u : ℝ, 0 < L ∧ 0 < u ∧ ∀ n : ℕ, 1 ≤ n → ∀ᶠ s : ℝ≥0 in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Coupling μ s n),
        (∑ i, ∫ ω, W.increase i ω ^ 2 ∂μ) ≤
          a*n + L*∑ i, μ.real {ω | u < W.increase i ω} := by
  obtain ⟨D,hD,ht⟩ := routes
  obtain ⟨A,p,hA,hp,h⟩ := Range.discrepancy
  obtain ⟨L,hL,hl⟩ := paid hA hp
  let u := √(a/4)
  let ε := (a/4)/(2*(8*D+2*L))
  have hu : 0 < u := by unfold u;positivity
  have hε : 0 < ε := by unfold ε;positivity
  have he : u^2+(2*ε*(8*D+2*L)+a/2) = a := by
    have hh : ε*(2*(8*D+2*L)) = a/4 := div_mul_cancel₀ _ (by positivity)
    unfold u
    rw [sq_sqrt (by positivity)]
    linarith only [hh]
  obtain ⟨C,hC,hc⟩ := h ε hε
  refine ⟨4*C,u,by positivity,hu,fun n hn => ?_⟩
  obtain ⟨η,hη,hx⟩ := excess (half_pos ha) n hn
  obtain ⟨U,δ,hU,hδ,hb⟩ := cover hη D n
  filter_upwards [ht,hc U hU δ hδ,eventually_ge_atTop 1,
    (spatialWidth_tendsto beta_growth).eventually (eventually_ge_atTop 2)]
    with s ht hc hs hs' Ω _ μ _ W
  obtain ⟨T⟩ := ht n hn W
  obtain ⟨Y,G,hm,hn',hy,hG,hg,hv⟩ := hc
  obtain ⟨B,hB,hb',hg'⟩ := hb s T hG hg
  choose F hi hi' hj hj' using hx s hs W B hB hb'
  have hZ := hl s n Y hm hn' hy
  obtain ⟨H,hH,hH',hh⟩ := hZ.observations hs' T W.old_law
  obtain ⟨J,hJ,hJ',hk⟩ := hZ.observations hs' T W.new_law
  obtain ⟨h₁,h₂⟩ := effort_mean T hε hH hH' hJ hJ' hi hj
  have h₃ := expectation h₁ h₂ (compare_all hs' hε hC hn' hv hg' hi' hj' hh hk u)
  rwa [he] at h₃

end
end KPZ.MarkedRows
