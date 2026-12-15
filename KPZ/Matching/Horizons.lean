module

public import KPZ.Matching.Random

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Intervals

theorem sampled (N : ℝ≥0) {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ p ∂markedLaw N, Annulus.Sampled (horizons S p.1 N) p.2 := by
  obtain ⟨F,hF,hf,h⟩ := RandomCuts.cover N hS
  have h₀ : ∀ᵐ p ∂markedLaw N, ∀ a ∈ F, read p.2 (a p.1) (a p.1) = empty :=
    (ae_ball_iff hF).mpr fun _ ha => RandomCuts.empty_ae N (hf _ ha)
  have h₁ : ∀ᵐ p ∂markedLaw N, ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a p.1 ≤ b p.1 → b p.1 ≤ c p.1 →
      read p.2 (a p.1) (c p.1) =
        KPZ.join (read p.2 (a p.1) (b p.1),read p.2 (b p.1) (c p.1)) :=
    (ae_ball_iff hF).mpr fun _ ha => (ae_ball_iff hF).mpr fun _ hb =>
      (ae_ball_iff hF).mpr fun _ hc => RandomCuts.append_ae N (hf _ ha) (hf _ hb) (hf _ hc)
  have h₂ : ∀ᵐ p ∂markedLaw N, ∀ a ∈ F, ∀ b ∈ F, ∀ B : Box, ∃ m : ℕ, 0 < m ∧
      Range.Isolated (duration (a p.1) (b p.1)) m B (timeShift (a p.1) (timeline p.2)) :=
    (ae_ball_iff hF).mpr fun _ ha => (ae_ball_iff hF).mpr fun _ hb =>
      RandomCuts.isolated_ae N (hf _ ha) (hf _ hb)
  have h₃ : ∀ᵐ p ∂markedLaw N, ∀ a ∈ F, ∀ b ∈ F, ∀ x,
      FiniteDepth (read p.2 (a p.1) (b p.1)) x :=
    (ae_ball_iff hF).mpr fun _ ha => (ae_ball_iff hF).mpr fun _ hb =>
      RandomCuts.depth_ae N (hf _ ha) (hf _ hb)
  have hr : ∀ᵐ p ∂markedLaw N, Regular p.2 := Measure.quasiMeasurePreserving_snd.ae regular
  filter_upwards [h₀,h₁,h₂,h₃,hr] with p he hc hs hd hreg
  refine ⟨⟨hreg,⟨?_,?_,?_⟩⟩,?_⟩
  · intro a ha B
    obtain ⟨u,hu,rfl⟩ := h _ _ ha
    exact congrFun (he u hu) B
  · intro a b c ha hb hd' hab hbc B
    obtain ⟨u,hu,rfl⟩ := h _ _ ha
    obtain ⟨v,hv,rfl⟩ := h _ _ hb
    obtain ⟨w,hw,rfl⟩ := h _ _ hd'
    exact congrFun (hc u hu v hv w hw hab hbc) B
  · intro a b ha hb hab B
    obtain ⟨u,hu,rfl⟩ := h _ _ ha
    obtain ⟨v,hv,rfl⟩ := h _ _ hb
    obtain ⟨m,hm,hi⟩ := hs u hu v hv B
    refine ⟨fun j => Range.cut (duration (u p.1) (v p.1)) m j + u p.1,m,
      fun _ _ h => add_le_add_left (Range.cut_mono _ _ h) _,?_,?_,cut_mem ha hb m,
      fun j hj => hi ⟨j,hj⟩⟩
    · simp [Range.cut]
    · dsimp only
      rw [Range.cut_last _ hm,Comparison.Endpoint.span hab,sub_add_cancel]
  · intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := h _ _ ha
    obtain ⟨v,hv,rfl⟩ := h _ _ hb
    exact hd u hu v hv

end
end KPZ.Matching
