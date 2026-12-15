module

public import KPZ.NestCylinder.Measurable
public import KPZ.NestCylinder.Test

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration
open Ramp (Prices)
variable {N r : ℝ≥0} {a b A D L ε : ℝ} {J : Prizes} {B E : Box} {u : Option ℝ}

theorem read_faces (ha : ∃ i : ℤ, a = i) (hb : ∃ i : ℤ, b = i)
    (E : Box) (N : ℝ≥0) (y z : Input) :
    read (fill (rectangle a b E) y z) 0 a = read y 0 a ∧
    read (fill (rectangle a b E) y z) b N = read y b N ∧
    read (fill (rectangle a b E) y z) a b E = read z a b E := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  refine ⟨funext fun _ => local_read ?_,funext fun _ => local_read ?_,local_read ?_⟩
  · intro m _ hm x _
    apply fill_outside
    intro h
    exact (not_le.mpr (show m < i by simpa using hm)) (by simpa using h.1)
  · intro m hm _ x _
    apply fill_outside
    intro h
    exact (not_lt.mpr (show j ≤ m by simpa using hm)) (by simpa using h.2.1)
  · intro m hi hj x hx
    apply fill_inside
    exact ⟨hi,hj,hx⟩

theorem slice_prob (ha₀ : 0 ≤ a) (hbN : b ≤ N) (hr : b-a = (r:ℝ))
    (hai : ∃ i : ℤ, a = i) (hbi : ∃ i : ℤ, b = i) (hBE : B ⊆ E)
    (h : ∀ P, historyLaw E r (test P B (speed*r-A) L u) ≤ ENNReal.ofReal ε) :
    ∀ᵐ y ∂law, Coarse.prob (rectangle a b E) (SliceFault N J a b B A L u) y ≤
      ENNReal.ofReal ε := by
  let S : Set ℝ := {0,a,b,(N:ℝ)}
  have hS : S.Countable := by simp [S]
  have h₀ : 0 ∈ Band.cuts S := Band.subset_cuts _ (by simp [S])
  have ha : a ∈ Band.cuts S := Band.subset_cuts _ (by simp [S])
  have hb : b ∈ Band.cuts S := Band.subset_cuts _ (by simp [S])
  have hN : (N:ℝ) ∈ Band.cuts S := Band.subset_cuts _ (by simp [S])
  have hab := sub_nonneg.mp (hr.ge.trans' r.coe_nonneg)
  have hf : MeasurePreserving (fun p : Input × Input => fill (rectangle a b E) p.1 p.2)
      (law.prod law) law := measurePreserving_fst.comp (swap_law _)
  have he := Measure.ae_ae_of_ae_prod (hf.quasiMeasurePreserving.ae (Annulus.sampled hS))
  filter_upwards [Annulus.sampled hS,he] with y hy hz
  have hp := hy.depth 0 h₀ a ha
  have hq := hy.depth b hb N hN
  have hv := h (faces J E _ _ hp hq)
  have hm : MeasurePreserving (fun z => read z a b E) law (historyLaw E r) := by
    rw [← show duration a b = r by simp [duration,hr]]
    exact (clocks_in _ E).comp (read_law a b)
  rw [← hm.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet] at hv
  refine (measure_mono_ae ?_).trans hv
  filter_upwards [hz] with z hs hw
  obtain ⟨hp',hq',he'⟩ := read_faces hai hbi E N y z
  have hx := test_of_fault hs h₀ hN ha hb ha₀ hab hbN hp hq hp' hq' hBE hw
  rw [hr,he'] at hx
  exact hx

end
end Nest

end Coordinates

end Response

end KPZ
