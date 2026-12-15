module

public import KPZ.GapMove.Join

@[expose] public section

namespace KPZ.GapMove

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set Jump Comparison.Endpoint

variable {ν P Q : FieldLaw} {σ : LineLaw} {τ : Time}
  {a b c d e l p q r s t u v x y z g δ ε M B C : ℝ} {i j k L N : ℕ}

theorem estimate (h : Normalized σ P) (h' : Normalized σ Q)
    (hr : Ready σ P Q τ (2*M-2) g d ε) (hM : 2 ≤ M) (he : 10*ε ≤ δ)
    (hi : Except (σ : Measure Line) ε (Osc (2*M) g (tolerance τ g)))
    (hl : Except (source σ P τ (-2*M)) ε (Tracks (-(2*M)) (2*M) (tolerance τ g)))
    (hq : Except (source σ Q τ (-2*M)) ε (Tracks (-(2*M)) (2*M) (tolerance τ g))) :
    Estimate σ P Q τ M g δ := by
  have hg := hr.gap
  have he₀ := hr.error
  have h₁ : -(2*M-2)-2 = -2*M := by ring
  have h₂ : 2*M-2+2 = 2*M := by ring
  refine ⟨fun _ hz hz' G G' => move hr hM hz hz' G G' (by linarith),?_,?_,?_⟩
  · rintro z ⟨ha,hb⟩ G
    obtain ⟨Γ,r⟩ := reframe hr hM (z := z) ⟨ha,by linarith⟩ G
    have hh := Γ.right_side
    rw [r] at hh
    unfold base at hh
    rw [h₁,h₂] at hh
    exact hh.mono (subset_univ _) (Icc_subset_Icc (by linarith) (by linarith)) (by linarith)
  · rintro z ⟨ha,hb⟩ G
    obtain ⟨Γ,r⟩ := reframe hr hM (z := z) ⟨by linarith,hb⟩ G
    have hh := Γ.left_side
    rw [r] at hh
    unfold base at hh
    rw [h₁] at hh
    exact hh.mono (Icc_subset_Icc (by linarith) (by linarith)) (subset_univ _) (by linarith)
  intro z hz G
  obtain ⟨Γ,r⟩ := reframe hr hM hz G
  have hh := regular_of_marginals Γ.left_side Γ.right_side h h' hr.gap hr.small
    (tolerance_nonneg τ g) (by rwa [h₂]) (by unfold base; rwa [h₁,h₂])
    (by unfold base; rwa [h₁,h₂]) (position hM hz)
  rw [← r]
  exact (hh.mono he).imp fun _ hw => hw.tracks.mono (by linarith) (by linarith) le_rfl

theorem at_scale (h : Normalized σ P) (h' : Normalized σ Q)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q)
    (ha : Flat.Adjoint σ Q) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ M : ℝ, 2 ≤ M → 4*M ≤ t^L →
      ∀ δ : ℝ, 10*(1/t^N) ≤ δ → Estimate σ P Q τ M (buffer t) δ := by
  filter_upwards [ready_poly h h' hs hs' ha L N,current h L N,current h' L N,
    oscillation h.brownian L N] with t hr hl hq hi τ hτ M hM hm δ he
  have hm' : 2*(2*M) ≤ t^L := by linarith
  have hm₀ : 0 ≤ 2*M := by linarith
  exact estimate h h' (hr τ hτ (2*M-2) (by linarith) (by linarith)) hM he
    (hi τ hτ _ hm₀ hm') (hl τ hτ _ hm₀ hm' _) (hq τ hτ _ hm₀ hm' _)

end
end KPZ.GapMove
