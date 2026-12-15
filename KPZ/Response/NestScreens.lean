module

public import KPZ.Response.NestResample
public import KPZ.Response.NestDecay
public import KPZ.NestGrid.Theorem
public import KPZ.NestTests.Theorem
public import KPZ.NestTests.Scales
public import KPZ.NestTransport.Theorem
public import KPZ.NestTransport.Retained

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Geometry Shell

variable {μ : Modulus} {d : Bounds μ} {D ξ ξ₀ γ τ : ℝ} {u : Option ℝ}
    {M ε : ℝ≥0∞} {r N : ℝ≥0} {e : Experiment} {c : Center} {z : Tile}
    {T S : Set ℝ} {x : Input}

structure Screen (d : Bounds μ) (D ξ γ τ : ℝ) (u : Option ℝ)
    (M ε : ℝ≥0∞) (r N : ℝ≥0) (e : Experiment) where
  grid : ProbeGrid d.Q d.C r N e M
  bad : Tile → Set Input
  small : ∀ z ∈ grid.centers, Rare (box d.Q r z) (bad z) ε
  detection : ∀ {c z T S x}, z ∈ grid.centers → Nearby d.Q c z N r T →
    (∀ s ∈ S, s+c.2 ∈ T) → (∀ q : ℚ, (q:ℝ) ∈ S) → Clear μ d.K τ c N r T x →
    (c,recenter c x) ∈ faults S e N r D ξ u →
    ∃ B A, Discovered T B A ξ γ r N e z (bad z) c x

def Screen.layer (h : Screen d D ξ γ τ u M ε r N e) : Layer :=
  ⟨h.grid.centers,box d.Q r,probe d.Q d.C r N e h.grid.S h.grid.T,h.bad⟩

theorem Screen.controlled (h : Screen d D ξ γ τ u M ε r N e) :
    Nest.Controlled h.layer M ε :=
  ⟨h.grid.measurable,h.small,h.grid.second⟩

theorem screens (μ : Modulus) (hD : 1 ≤ D) (hu : ∀ w ∈ u, 0 < w) (hξ₀ : 0 < ξ₀) :
    ∃ (d : Bounds μ) (ξ γ τ : ℝ) (M ε : ℝ≥0∞), 0 < ξ ∧ ξ ≤ ξ₀ ∧
    0 < γ ∧ γ ≤ 1/1000 ∧ 0 < τ ∧ M ≠ ⊤ ∧ ε ≠ ⊤ ∧
    (rate M ε).toReal ≤ exp (-((160:ℝ)+1)) ∧
    ∀ᶠ l : ℕ in atTop, ∀ N : ℝ≥0, ∀ e : Experiment,
      Nonempty (Screen d D ξ γ τ u M ε (dyad l) N e) := by
  obtain ⟨B,A,K₀,τ,δ,hB,hA,hτ,hδ,_,hd⟩ := discover μ hD hu
  obtain ⟨d,hQ,hK⟩ := bounds μ B K₀
  obtain ⟨M,hM,hg⟩ := probe_grid d.width d.probe
  obtain ⟨ε,he,hε⟩ := rate_small M 160
  obtain ⟨ξ,hξ,hξ',γ,hγ,hγ',hm⟩ := mesh hQ hB hA hu he (lt_min hξ₀ zero_lt_one) hδ
  refine ⟨d,ξ,γ,τ,M,ENNReal.ofReal ε,hξ,(le_min_iff.mp hξ').1,hγ,hγ',hτ,hM,
    ENNReal.ofReal_ne_top,by simpa using hε,?_⟩
  filter_upwards [hg,hm] with l hg hm N e
  obtain ⟨g⟩ := hg N e
  choose! F hF htest using fun z hz => hm N e z (g.inside z hz).1 (g.inside z hz).2
  refine ⟨g,F,hF,?_⟩
  intro c z T S x hz hn hs hq hx hf
  exact ⟨B,A,hd hK hτ le_rfl hξ (le_min_iff.mp hξ').2 hγ (dyad_ge l)
    hn.width hn.before hn.after hn.integer hn.ready.initial hn.ready.terminal
    hn.whole hs hq hn.time hn.space hx (htest _ hz) hf⟩

end Nest

end Coordinates

end Response

end
end KPZ
