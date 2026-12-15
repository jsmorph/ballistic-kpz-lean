module

public import KPZ.Corner.Peaks.Cdf
public import KPZ.ReferenceCompact.Theorem
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw

public section

namespace KPZ.ReferenceCompact

open KPZDirectedLandscape Geodesics Filter Topology

theorem directed_landscape {Q : FieldLaw} {κ : ℕ → ℕ}
    (hc : Converges κ Q) (hκ : StrictMono κ) : IsDLLaw Q := by
  obtain ⟨γ,hg⟩ := hc.joint hκ
  have hQ := (limit hc hκ).1
  refine ⟨hQ.increments,hQ.composition,?_⟩
  intro s t hst h m ξ hξ b
  let : NeZero (m : ℕ) := ⟨m.property.ne'⟩
  rw [Corner.Peaks.evolve_event hQ s t hst h ξ b]
  exact Corner.Peaks.cdf hg h _ ξ hξ b

theorem exists_directed_landscape :
    ∃ Q : FieldLaw, IsDLLaw Q ∧ Laws.Limit Q ∧ Drift.QuadraticShape Q ∧
      Reference.Approximation Q := by
  obtain ⟨Q,κ,hκ,hc⟩ := subsequence
  exact ⟨Q,directed_landscape hc hκ,limit hc hκ⟩

end KPZ.ReferenceCompact
