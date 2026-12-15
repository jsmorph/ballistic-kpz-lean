module

public import KPZ.AiryOne.Fredholm.Kernel
public import KPZDirectedLandscape.KPZFixedPoint.Domains.JointMeasurability

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {m k : ℕ} {x y u v A B c M : ℝ} {ξ b : Fin m → ℝ}

theorem mqr_eq (h : FiniteWedge) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    mqrExtendedKernel h ⟨1,zero_lt_one⟩ ξ hξ = assemble (heightPart h) ξ hξ := by
  funext w z
  rfl

theorem cdf_limit {h : ℕ → FiniteWedge} (hc : 0 < c)
    (hl : ∀ x y u v : ℝ, Tendsto (fun n => heightPart (h n) x y u v) atTop
      (𝓝 (scaledCommon c x y u v)))
    (hb : ∀ x y A : ℝ, ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u v : ℝ, A ≤ u → A ≤ v → |heightPart (h n) x y u v| ≤ C * Real.exp (-M*(u+v)))
    (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    Tendsto (fun n => mqrCdf (h n) ⟨1,zero_lt_one⟩ ξ hξ b) atTop
      (𝓝 (cdf (fun i => ξ i/c^2) (fun i => b i/c))) := by
  let F := fun n => mqrExtendedKernel (h n) ⟨1,zero_lt_one⟩ ξ hξ
  have hm (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    KPZFixedPoint.measurable_mqrExtendedKernel _ _ _ _
  have he : Fast (fun n => heightPart (h n)) := hb
  obtain ⟨C,hC,hd⟩ := envelope he ξ b hξ
  have h₁ : ∀ᶠ n in atTop, Envelope b C (F n) := by
    filter_upwards [hd] with n hn
    rw [show F n = _ from mqr_eq (h n) ξ hξ]
    exact hn
  have h₂ (u v : Tag m) : Tendsto (fun n => F n u v) atTop (𝓝 (scaled c ξ u v)) := by
    rw [scaled_eq hc ξ hξ]
    exact (hl (ξ u.1) (ξ v.1) u.2 v.2).sub_const (orderedHeat ξ hξ u.1 v.1 u.2 v.2)
  rw [← dilation hc ξ b]
  exact (series_limit b hm h₂ hC h₁).2

end
end KPZ.AiryOne
