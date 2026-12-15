module

public import KPZ.Matching.Uniform

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Response.Coordinates.Shell

def GridEstimate (μ : Modulus) (D₀ K ξ ξ' w₀ k τ C r : ℝ) (d l₀ : ℕ) :=
  ∀ {D M : ℕ} (g : Grid D M), g.depth = d → (∀ i, l₀ ≤ g.level i) →
    (∀ i, (g.window i).width = ⌊D₀*spatialWidth (2^g.level i)⌋₊) →
    (∀ i, (g.window i).gate = ⌊w₀*spatialWidth (2^g.level i)⌋₊) →
    ∀ (S : Set ℝ), S.Countable → (∀ q : ℚ, (q:ℝ) ∈ S) →
    ∀ (E : Fin D → Fin M → Set Points), Events g E →
    (∀ i, ∀ q ∈ all E i, Annulus.Sampled (Band.cuts S) q.1.2 →
      Annulus.Sampled (Band.cuts S) q.2.2 →
      Geometry.Local (Band.cuts S) q.1.2 (2^g.level i) K τ μ ∧
      Geometry.Local (Band.cuts S) q.2.2 (2^g.level i) K τ μ) →
    ∃ R : Fin M → Set Pair, (∀ i, MeasurableSet (R i)) ∧
      (∀ i, Coordinates.Local (g.rows i) (fun u => u ∈ R i)) ∧
      (∀ i, freshLaw.real (R i)ᶜ ≤ exp (-k)) ∧
      ∃ a : g.Actions C, ∀ (N : ℝ≥0) (e f : Experiment) (L : ℝ),
        (∀ i, 5*L ≤ τ*beta (2^g.level i)) →
        ∀ᵐ q ∂pairLaw N, ∀ i, q ∈ all E i → (group q).2 ∈ R i →
          Original (Band.cuts S) q.1.2 q.1.1 N (2^g.level i) τ μ D₀ ξ ξ' w₀ e →
          Original (Band.cuts S) q.2.2 q.2.1 N (2^g.level i) τ μ D₀ ξ ξ' w₀ f →
          2*r ≤ (a i).ν.real {x | aligns e f N L g E a i q x}

theorem Bounds.Uniform.grid {μ : Modulus} {ξ ξ' w₀ k : ℝ} {d : ℕ}
    {A : Small μ ξ ξ' w₀} (h : Uniform A d k) :
    GridEstimate μ (D μ) (K μ) ξ ξ' w₀ k (ratio d) h.C (h.p/2) d h.threshold := by
  intro D M g hd hl hw hg S hS hr E hE he
  have hh (i : Fin M) := h.exists_trial (hl i) (by rw [← hd]; exact g.above i)
    hS hr (g.radius i) (by rw [← hd]; exact g.height i) (hw i) (hg i)
  let t := fun i => (hh i).2.some
  let a : g.Actions h.C := fun i => (t i).modify
  refine ⟨fun i => (t i).test,fun i => (t i).measurable,fun i => (t i).localRows,
    fun i => (t i).fail,a,?_⟩
  intro N e f L hL
  refine ae_all_iff.mpr fun i => ?_
  have hv : Invariant (g.window i).box (all E i) :=
    fun q => forall_congr' fun j => hE.invariant j i i le_rfl q
  have hu := (hh i).1.dyadic.chance (hh i).1.fine (hL i) (Band.cuts_countable hS)
    (Annulus.sampled hS) (t i) (he i) hv N e f
  rw [show 2*(h.p/2) = h.p from by ring]
  exact hu

end
end KPZ.Matching
