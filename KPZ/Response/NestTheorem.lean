module

public import KPZ.Response.NestRegular
public import KPZ.Response.NestSequence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Shell
open scoped ENNReal Classical

theorem rarely ⦃ρ lower D : ℝ⦄ (hρ : 0 < ρ) (hρ' : ρ < 1) (hl : 0 < lower) (hD : 1 ≤ D)
    (u : Option ℝ) (hu : ∀ w ∈ u, 0 < w) : Rarely ρ lower D u := by
  intro ξ₀ hξ₀
  obtain ⟨μ,hμ⟩ := regular_geometry hl
  obtain ⟨d,ξ,γ,τ,M,ε,hξ,hξ',hγ,hγ',hτ,hM,hε,hq,hs⟩ := screens μ hD hu hξ₀
  obtain ⟨l₁,hs⟩ := eventually_atTop.1 hs
  obtain ⟨l₀,hreg⟩ := hμ d.K hτ
  obtain ⟨K,hK,hgap⟩ := gap hξ hγ d.H
  let H := K * (rate M 1).toReal * exp ((↑(160:ℕ):ℝ)+1)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨ξ,H+1,lower/(K*(↑(160:ℕ):ℝ)),hξ,hξ',by positivity,by positivity,?_⟩
  intro b
  filter_upwards [room hρ hρ' (max l₀ l₁) b,hreg,eventually_gt_atTop 0] with
    n hr hreg hn N hnN hN e P m g hm hlow hhigh S hS hrat
  have h (i) := hr N hnN _ (hlow i) (hhigh i)
  let A := fun i => Classical.choice (hs _ ((le_max_right _ _).trans (h i).1) N e)
  refine ⟨danger (fun i => (A i).layer) K 160,
    ⟨exceptions_measurable g (Band.cuts_countable hS) _ _ _ _ _ _ _ _,
      danger_measurable (fun i => (A i).controlled),?_⟩,?_⟩
  · intro c _
    by_cases hz : c.1 ∈ Truncation.sites n
    · rw [ite_eq_left hz]
      have hi : Function.Injective g.level := by
        intro i j hij
        have := g.step i j
        omega
      have hT := combined_countable (fun i => (A i).grid.countable) c (Band.cuts_countable hS)
      apply le_trans _ (hreg N hN _ hi hm (fun i => (le_max_left _ _).trans (h i).1)
        (fun i => (h i).2.1) hT c (fun i => box d.Q (dyad (g.level i)) ((A i).grid.pick c)))
      refine measureReal_mono ?_
      intro x hx hw
      have he := hx.1.1
      exact hx.1.2 (few A hK hgap hγ' hnN he (fun i => (h i).2.2.1)
        (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2 _ he.start he.stop)
        (fun q => Band.subset_cuts _ (hrat q)) hx.2 hw)
    · refine le_trans (b := law.real ∅) (measureReal_mono ?_) (by simp [hz])
      intro x hx
      exact (hz hx.1.1.site).elim
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    exact (probability (fun i => (A i).controlled) hM hε hK (by decide : 0 < 160)
      (by simpa using hq) hn' hm).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end Nest

theorem Shell.meeting : Shell.MeetingInput := Nest.reduction Nest.rarely

end Coordinates

end Response

end
end KPZ
