module

public import KPZ.Unpinned.Radius
public import KPZ.Unpinned.Equality
public import KPZ.CurrentDerivatives.Theorem

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open CurrentDerivatives

variable {κ k : ℕ → ℕ} {P Q : FieldLaw}

/-- Lemma 34.1 for any subsequential exponential limit. The normalized law
gives stationarity for all linear drifts, mean current hp²/4, and forward
current and optimizer bounds. -/
theorem lemma_34_1 (hc : ReferenceCompact.Converges κ ν) (hκ : StrictMono κ)
    (hb : Brownian.Law σ 2) :
    ∃ h : Normalized σ ν,
      ReverseCurrent σ ν ∧
      Local σ ν Profiles.evolve offer sSup ∧ Local σ ν reverse reverseOffer sInf ∧
      (∀ m : ℕ,
        Estimates m (fun τ => fullMean σ ν τ m) (fun τ R => finiteMean σ ν τ m R) ∧
        Estimates m (fun τ => reverseMean σ ν τ m) (fun τ R => reverseFinite σ ν τ m R)) ∧
      ∀ τ : Time,
        MeasurePreserving (Profiles.evolve τ) ((law σ).prod (ν : Measure Passage)) (law σ) ∧
        MeasurePreserving (reverse τ) ((law σ).prod (ν : Measure Passage)) (law σ) ∧
        (∀ᵐ w ∂(law σ).prod (ν : Measure Passage), ∀ y,
          IsLeast (Set.range (reverseOffer τ w y)) (reverse τ w y)) ∧
        ‖transition h τ‖ ≤ 1 ∧
        ∀ b : Space σ, (ContinuousLinearMap.adjoint (transition h τ)) b =ᵐ[law σ]
          (fun f => ∫ F, b (reverse τ (f,F)) ∂(ν : Measure Passage)) := by
  obtain ⟨hn,hs,ha⟩ := ThreeJump.reference_assumptions hc hκ hb
  refine ⟨hn,reverse_bounds hn,forward_local hs,reverse_local hn hs,
    fun m => ⟨forward hn m,backward hn m⟩,fun τ => ?_⟩
  have h := preserves hn ha τ
  refine ⟨h.1,h.2,reverse_min hn τ,step_norm h.1,fun b => ?_⟩
  unfold transition
  rw [adjoint hn ha]
  exact step_apply h.2 b

/-- Proposition 36.1 for arbitrary subsequential deposition and exponential
limits in variance-two units. -/
theorem subsequential (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun n => PointSource.deposition (k n)) atTop (𝓝 P))
    (hq : ReferenceCompact.Converges κ Q) (hκ : StrictMono κ) (hb : Brownian.Law σ 2) :
    ∃ (hn : Normalized σ P) (hn' : Normalized σ Q), ∀ τ : Time,
      transition hn τ = transition hn' τ := by
  obtain ⟨hl,_,ha⟩ := ReferenceCompact.limit hq hκ
  obtain ⟨φ,σ',P',hφ,hr,hn,hn',_,he⟩ := Transition.subsequence hl ha hk
  obtain rfl := hb.unique hn.brownian
  have ht : P = P' := tendsto_nhds_unique (hp.comp hφ.tendsto_atTop) hr
  subst P'
  exact ⟨hn,hn',fun τ => equality hn hn' (he τ)⟩

end
end KPZ.Unpinned
