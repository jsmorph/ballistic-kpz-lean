module

public import KPZ.Encounter.One
public import KPZ.Matching.Grid

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Geometry
open Response.Coordinates.Shell
open Matching.Bounds
variable {D M : ℕ} {g : Grid D M} {n N : ℝ≥0} {S : Set ℝ} {e f : Experiment}
    {ρ G ξ ξ' w₀ L : ℝ} {μ : Modulus} {p : Parameters} {q : Sample}

variable {A : Small μ ξ ξ' w₀}

private theorem prepared (N : ℝ≥0) (hS : S.Countable) :
    ∀ᵐ q ∂pairLaw N, Matching.Prepared (Band.cuts S) N q.1 ∧
      Matching.Prepared (Band.cuts S) N q.2 := by
  have h : ∀ᵐ v ∂markedLaw N, Matching.Prepared (Band.cuts S) N v :=
    (Measure.quasiMeasurePreserving_snd.ae (Annulus.sampled hS)).and
      (Matching.sampled N (Band.cuts_countable hS))
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

theorem comparison {b : ℝ} (U : Uniform A p.depth p.k)
    (hC : U.C = p.C) (hr : U.p/2 = p.r) (hlo : p.lower = ρ/8) (hup : p.upper = 20)
    (hρ : 0 < ρ) (hn : 1 ≤ (n:ℝ)) (hN : n ≤ N)
    (h : Schedule n N ρ G (Matching.Bounds.D μ) w₀ p.depth U.threshold g)
    (hL : (log (n:ℝ))^b ≤ n)
    (hl : ∀ i, 5*(log (n:ℝ))^b ≤ ratio p.depth * beta (2^g.level i))
    (hS : S.Countable) (hrat : ∀ z : ℚ, (z:ℝ) ∈ S)
    {E : Fin D → Fin M → Set Points} (hE : Events g E) (ht : Tail N g E p.k)
    (he : ∀ i, ∀ v ∈ all E i, Annulus.Sampled (Band.cuts S) v.1.2 →
      Annulus.Sampled (Band.cuts S) v.2.2 →
      AtRadius μ (Band.cuts S) v.1.2 N (2^g.level i) (K μ) (ratio p.depth) ∧
      AtRadius μ (Band.cuts S) v.2.2 N (2^g.level i) (K μ) (ratio p.depth))
    (a : One p e n N g S ρ ((log (n:ℝ))^b) (Matching.Bounds.D μ) ξ ξ' w₀)
    (a' : One p f n N g S ρ ((log (n:ℝ))^b) (Matching.Bounds.D μ) ξ ξ' w₀) :
    Nonempty (Shell.Comparison p e f n N b) := by
  have hU := U.grid g h.depth h.start h.width h.gate S hS hrat E hE
  rw [hC,hr] at hU
  have hh (i : Fin M) : Level A S (g.window i) p.depth (g.level i) :=
    (U.exists_trial (h.start i) (by rw [← h.depth]; exact g.above i)
      hS hrat (g.radius i) (by rw [← h.depth]; exact g.height i) (h.width i) (h.gate i)).1
  obtain ⟨R,hm,hs,hf,c,hc⟩ := hU
    (fun i v hv h₁ h₂ => ⟨(he i v hv h₁ h₂).1.bounded,(he i v hv h₁ h₂).2.bounded⟩)
  refine ⟨⟨M,D,by rw [hlo]; exact h.many,by rw [hup]; exact h.few,g,h.depth.le,
    _,le_rfl,hL,E,hE,ht,R,hm,hs,hf,c,a.enc,a'.enc,?_,?_⟩⟩
  · have hw := ae_all_iff.mpr (fun i => ready_ae N (g.window i))
    filter_upwards [prepared N hS,hw] with v hy hw hz i hi
    obtain ⟨h₁,h₂⟩ := he i v hi hy.1.1 hy.2.1
    exact ⟨a.confined h hn hN hρ (hh i) (hl i) hz.1 h₁ hy.1.2 (hw i).1,
      a'.confined h hn hN hρ (hh i) (hl i) hz.2 h₂ hy.2.2 (hw i).2⟩
  · filter_upwards [prepared N hS,hc N e f _ hl] with v hy hv hz i hi hR hr₁ hr₂
    obtain ⟨h₁,h₂⟩ := he i v hi hy.1.1 hy.2.1
    exact hv i hi hR (a.original h hn hN hρ hrat (hl i) hz.1 h₁ hy.1.2 hr₁)
      (a'.original h hn hN hρ hrat (hl i) hz.2 h₂ hy.2.2 hr₂)

end
end KPZ.Encounter
