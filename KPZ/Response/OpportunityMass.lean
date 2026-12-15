module

public import KPZ.Response.RareMass
public import KPZ.Response.Frequent

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

namespace Trial

variable {N n : ℝ≥0} {C L r δ ε : ℝ} {e f : Experiment} {M B : ℕ} {t : Fin M → Trial N C}
  {s₁ s₂ : Set Sample} {u v : Fin M → Set Sample} {R : Fin M → Set Points}

theorem Geometry.unsafe_mass (h : Geometry e f L r t s₁ s₂ u v R)
    (he : e.Separated) (hf : f.Separated) (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (hL : 1 ≤ L) (hε : 0 ≤ ε) (h₁ : MeasurableSet s₁) (h₂ : MeasurableSet s₂)
    (hR : ∀ i, MeasurableSet (R i)) (hr : Rare N ((s₁ ×ˢ s₂) ∩ (regular t R r)ᶜ) ε) :
    (pairMass e f N n L).real (Trial.safe t e f L r)ᶜ ≤
      (mass e N).real s₁ᶜ * (mass f N).real Set.univ +
      (mass e N).real Set.univ * (mass f N).real s₂ᶜ +
      (6*L^2)^2 * (ε * (3*(n:ℝ)^6)^2) := by
  have hL₀ := zero_le_one.trans hL
  have := pairMass_finite he hf N n hL₀
  let μ := pairMass e f N n L
  have ha : μ ≪ pairLaw N := withDensity_absolutelyContinuous _ _
  have hs : (Trial.safe t e f L r)ᶜ ≤ᵐ[μ] (s₁ ×ˢ s₂)ᶜ ∪ ((s₁ ×ˢ s₂) ∩ (regular t R r)ᶜ) := by
    filter_upwards [h.safe.filter_mono ha.ae_le] with p hp hbad
    by_cases h₀ : p ∈ s₁ ×ˢ s₂
    · exact .inr ⟨h₀,fun hg => hbad (hp h₀ hg)⟩
    · exact .inl h₀
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans
    ((measureReal_union_le _ _).trans (add_le_add (pairMass_outside he hf N n hL₀ s₁ s₂) ?_))
  exact hr.mass_bound hε ((h₁.prod h₂).inter (regular_measurable t hR r).compl) he hf hn hN hL

theorem Geometry.trials (h : Geometry e f L r t s₁ s₂ u v R)
    (he : e.Separated) (hf : f.Separated) (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (hL : 1 ≤ L) (hε : 0 ≤ ε) (h₁ : MeasurableSet s₁) (h₂ : MeasurableSet s₂)
    (hR : ∀ i, MeasurableSet (R i)) (hr : Rare N ((s₁ ×ˢ s₂) ∩ (regular t R r)ᶜ) ε)
    (hB : 0 < B) (hM : 8*B ≤ M) (hs : Spaced t B)
    (hx : Experiment.weightMass N (e.discarded n L) ≤ ENNReal.ofReal δ)
    (hy : Experiment.weightMass N (f.discarded n L) ≤ ENNReal.ofReal δ)
    (hδ : (mass e N).real s₁ᶜ * (mass f N).real Set.univ +
      (mass e N).real Set.univ * (mass f N).real s₂ᶜ +
      (6*L^2)^2 * (ε * (3*(n:ℝ)^6)^2) ≤ δ)
    {m : ℝ} (hm : m ≤ ((M/(2*B)/3 : ℕ) : ℝ)) : e.HasTrials f N δ C r m := by
  have hu := (h.unsafe_mass he hf hn hN hL hε h₁ h₂ hR hr).trans hδ
  have h₀ := measureReal_nonneg.trans hu
  have hL₀ := zero_le_one.trans hL
  refine hasTrials (clipped_masked hL₀ h₀ hx) (clipped_masked hL₀ h₀ hy)
    hL₀ hB hM hs ?_ hm
  let x := Experiment.clippedBulk (site_law N) hL₀ h₀ hx
  let y := Experiment.clippedBulk (site_law N) hL₀ h₀ hy
  have hpair : weighted (pairLaw N) (x.W y) ≤ pairMass e f N n L := by
    apply withDensity_mono
    exact ae_of_all _ fun q => ENNReal.ofReal_le_ofReal (x.W_le y q)
  have := pairMass_finite he hf N n hL₀
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (hpair _)).trans hu

end Trial

end Coordinates

end Response

end
end KPZ
