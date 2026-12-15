module

public import KPZ.Response.HorizonGlobal

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

structure AtRadius (μ : Modulus) (S : Set ℝ) (y : Input) (N r : ℝ≥0) (K τ : ℝ) : Prop where
  bounded : Geometry.Local S y r K τ μ
  from_maximal : ∀ {c : Center}, 8*(r:ℝ) ≤ c.2 → 8*(r:ℝ) ≤ N-c.2 →
    Sampled (horizons S c N) y → ∀ {J L},
    Maximal J N c y L → Geometry.Global S y c N r τ μ J

variable {g : Descent} {d : ComparisonData} {τ k : ℝ}

theorem at_radius (he : d.ε = g.ε) :
    ∃ μ : Modulus, ∀ K : ℝ, ∀ ⦃τ : ℝ⦄, 0 < τ →
    ∀ᶠ l : ℕ in atTop, ∀ {D : ℕ} {T : Set ℝ} {y : Input} {N : ℝ≥0},
      Covers g D N → 32*(dyad l:ℝ) ≤ N → Tested d (Band.cuts T) y D l →
      AtRadius μ (Band.cuts T) y N (dyad l) K τ := by
  obtain ⟨A⟩ := constants he
  obtain ⟨μ,hμ,h⟩ := local_bounds he A.radius_ge
  refine ⟨μ,?_⟩
  intro K τ hτ
  filter_upwards [g.gentle A.J,dyad_tendsto.eventually (h K hτ)] with l hg h' D T y N hd hN hy
  have hk : l+3 < D := by
    have hh := hd.index (l := l) (j := 0) (by rw [g.stage_zero]; linarith only [hN])
    simp only [Descent.index,Nat.mul_zero,Nat.add_zero] at hh
    omega
  obtain ⟨h₁,h₂⟩ := h' (show Test d (Band.cuts T) y (dyad l) from ⟨l,D,rfl,hy,hk⟩)
  refine ⟨h₁,?_⟩
  intro c hc hc' hs J L hJ
  have hh : Horizon d (Band.cuts T) y D l c N := ⟨hy,hs,hc,hc'⟩
  exact hh.global he (show A.Gentle l from hg) hd hN hμ h₂ hJ

/-- Uniform control for both assignments under the shell swaps of §28. -/
theorem geometry (hk : 0 < k) :
    ∃ (μ : Modulus) (G : ℝ), 1 ≤ G ∧ ∀ K : ℝ, ∀ ⦃τ : ℝ⦄, 0 < τ →
    ∃ l₀ : ℕ, ∀ {D M : ℕ} (h : Grid D M) (N : ℝ≥0),
      (∀ i, l₀ ≤ h.level i) → (∀ i, 32*(dyad (h.level i):ℝ) ≤ N) →
      (∀ ⦃j : ℕ⦄, (dyad j:ℝ) ≤ G*N → j < D) →
      ∀ (T : Set ℝ), T.Countable → (∀ q : ℚ, (q:ℝ) ∈ T) →
      ∃ E : Fin D → Fin M → Set Points, Events h E ∧ Tail N h E k ∧
        ∀ i, ∀ q ∈ all E i, Sampled (Band.cuts T) q.1.2 → Sampled (Band.cuts T) q.2.2 →
          AtRadius μ (Band.cuts T) q.1.2 N (dyad (h.level i)) K τ ∧
          AtRadius μ (Band.cuts T) q.2.2 N (dyad (h.level i)) K τ := by
  obtain ⟨g⟩ := descent
  obtain ⟨d,he,hd⟩ := comparisons g.step.pos (by linarith only [g.step.small]) hk
  obtain ⟨μ,hμ⟩ := at_radius he
  refine ⟨μ,(g.K:ℝ)^3,one_le_pow₀ g.one.le,?_⟩
  intro K τ hτ
  obtain ⟨l₀,hl⟩ := eventually_atTop.1 (hμ K hτ)
  refine ⟨l₀,?_⟩
  intro D M h N hm hN hD T hT hq
  obtain ⟨E,hE,ht,hc⟩ := hd h N (Band.cuts T) (Band.cuts_countable hT)
    (fun q => Band.subset_cuts T (hq q))
  refine ⟨E,hE,ht,?_⟩
  intro i q hu h₁ h₂
  obtain ⟨h₃,h₄⟩ := hc i q hu h₁ h₂
  exact ⟨hl _ (hm i) hD (hN i) h₃,hl _ (hm i) hD (hN i) h₄⟩

end Shell

end Coordinates

end Response

end
end KPZ
