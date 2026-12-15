module

public import KPZ.NestTransport.Diameter

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Calibration Geometry Discovery

/-- A meeting or diameter failure yields a test interval disjoint from
any replacement confined to the central interval of radius γr. -/
theorem discover {D : ℝ} (μ : Modulus) (hD : 1 ≤ D) {u : Option ℝ} (hu : ∀ w ∈ u, 0 < w) :
    ∃ B A K₀ τ₀ δ : ℝ, 1 ≤ B ∧ 1 ≤ A ∧ 0 < τ₀ ∧ 0 < δ ∧ δ ≤ 1/64 ∧
    ∀ ⦃K τ ξ γ : ℝ⦄, K₀ ≤ K → 0 < τ → τ ≤ τ₀ → 0 < ξ → ξ ≤ 1 → 0 < γ →
    ∀ ⦃c : Center⦄ ⦃N r : ℝ≥0⦄ ⦃T : Set ℝ⦄ ⦃x : Input⦄ ⦃e : Experiment⦄ ⦃z : Tile⦄
      ⦃F : Set Input⦄ ⦃S : Set ℝ⦄, 1 ≤ r → 1 ≤ spatialWidth r →
      64*(r:ℝ) ≤ c.2 → 64*(r:ℝ) ≤ N-c.2 → (∃ i : ℤ, (r:ℝ) = i) →
      0 ∈ T → (N:ℝ) ∈ T → (∀ k : ℤ, (k:ℝ) ∈ T) → (∀ s ∈ S, s+c.2 ∈ T) →
      (∀ q : ℚ, (q:ℝ) ∈ S) → |(z.1:ℝ)-c.2| ≤ (r:ℝ)/8 → |(z.2:ℝ)-c.1| ≤ spatialWidth r →
      Clear μ K τ c N r T x → DetectsAt B A ξ γ δ r N e z F u →
      (c,recenter c x) ∈ faults S e N r D ξ u → Discovered T B A ξ γ r N e z F c x := by
  have he : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ w ∈ u, ε ≤ w/640 := by
    cases u with
    | none => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
    | some w =>
      have hw := hu w rfl
      exact ⟨min 1 (w/640),by positivity,min_le_left _ _,by simp⟩
  obtain ⟨ε,hε,h₁,h₂⟩ := he
  have hA := hD.trans (allowance_ge μ hD)
  refine ⟨D+1,8*allowance μ D,allowance μ D,ε,μ.δ (allowance μ D) ε,
    by linarith only [hD],by linarith only [hA],hε,μ.positive hA hε h₁,μ.small hA hε h₁,?_⟩
  intro K τ ξ γ hK _ hτ _ hξ _ c N r T x e z F S hr _ hl hr' hi h₀ hN hiT hS hq ht hz hc hd hf
  obtain ⟨i,hi⟩ := hi
  have ha : -8*(r:ℝ) ∈ relative c T :=
    Band.subset_cuts _ (.inl ⟨-8*(i:ℚ),by push_cast; rw [hi]⟩)
  have hb : 8*(r:ℝ) ∈ relative c T :=
    Band.subset_cuts _ (.inl ⟨8*(i:ℚ),by push_cast; rw [hi]⟩)
  have hcent : c.2 ∈ T := by simpa using hS 0 (by simpa using hq 0)
  have h : Scope μ D K τ ξ N r c T x := ⟨hc,hD,hK,hξ,zero_lt_one.trans_le hr,
    by linarith only [hl,r.coe_nonneg],by linarith only [hr',r.coe_nonneg],ha,hb,h₀,hcent,hN⟩
  have hJ : ∃ J, (J = e.A ∨ J = e.B) ∧ Failed S N r D ξ u J (c,recenter c x) :=
    Or.elim hf (fun h => ⟨_,.inl rfl,h⟩) fun h => ⟨_,.inr rfl,h⟩
  obtain ⟨J,hJ,hf⟩ := hJ
  cases u with
  | none => exact h.meeting hiT hS ht hz hd hJ hf
  | some w => exact h.diameter hε h₁ hτ (h₂ w rfl) hiT ht hz hd hJ hf

end
end Nest

end Coordinates

end Response

end KPZ
