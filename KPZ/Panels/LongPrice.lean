module

public import KPZ.Panels.Price
public import KPZ.Trace.Conditions

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice Hull

variable {J P : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup}
  {κ K₀ h K ε η : ℝ} {B : ℕ → ℕ} {L : ℝ}

theorem long_price (hs : Spacing J P) (hκ : 0 < κ)
    (h₀ : Supports (U:Filter ℕ) C P κ K₀) (hK : Supports (U:Filter ℕ) C P h K)
    (X : ℕ → ℕ → Inputs → ℤ → ℤ)
    (he : ∀ η > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ Eligible (C n) (B n) L N ω (X n N ω)} ≤ η)
    (ht : Trace.SmallTail (U:Filter ℕ) (fun n => inputs (C n).Λ)
      (fun n => (C n).saving P (radius P))
      (fun n N ω => trace (C n) (X n N ω) N (4*J)))
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | payment (C n) (X n N ω) N ω + ε*N <
        h*displacement (C n) (X n N ω) N - K*N} ≤ η := by
  obtain ⟨δ,hd,hδ⟩ := long_price_uniform hs hκ h₀ hK B L hε
  have hp : 0 < η/3 := by positivity
  obtain ⟨A,hA,hA'⟩ := (hδ.and (ht δ hd (η/3) hp)).exists
  filter_upwards [hA,hA',he _ hp] with n hn hn' hn''
  filter_upwards [hn.measure hp,hn',hn''] with N hN hN' hN''
  let E := {ω | ¬ Eligible (C n) (B n) L N ω (X n N ω)}
  let H := {ω | δ*N < highSavings (C n) P A ω (cells (C n) (X n N ω) N (4*J))}
  let G := {ω | ¬ ∀ Y, Eligible (C n) (B n) L N ω Y →
    highSavings (C n) P A ω (cells (C n) Y N (4*J)) ≤ δ*N →
    h*displacement (C n) Y N-K*N ≤ payment (C n) Y N ω+ε*N}
  have hH : (inputs (C n).Λ).real H ≤ η/3 := by
    simpa only [H,trace_sum] using hN'
  have hi : {ω | payment (C n) (X n N ω) N ω + ε*N <
        h*displacement (C n) (X n N ω) N - K*N} ⊆ G ∪ (H ∪ E) := by
    intro ω hω
    by_cases hx : Eligible (C n) (B n) L N ω (X n N ω)
    · by_cases hy : δ*N < highSavings (C n) P A ω (cells (C n) (X n N ω) N (4*J))
      · exact .inr (.inl hy)
      exact .inl fun hv => (not_lt.mpr (hv _ hx (le_of_not_gt hy))) hω
    exact .inr (.inr hx)
  apply (measureReal_mono hi (measure_ne_top _ _)).trans
  apply (measureReal_union_le G (H ∪ E)).trans
  exact (add_le_add hN ((measureReal_union_le H E).trans (add_le_add hH hN''))).trans_eq
    (by ring)

end
end KPZ.Panels
