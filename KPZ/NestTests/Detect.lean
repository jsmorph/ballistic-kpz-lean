module

public import KPZ.NestTests.Panels

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

namespace Panels

variable {h δ B A ξ : ℝ} {r N : ℝ≥0} {e : Experiment} {z : Tile} {F : Set Input}
  {u : Option ℝ}

def threshold (r : ℝ≥0) (u : Option ℝ) := u.map (fun w => w/20*spatialWidth r)

def event (B A ξ : ℝ) (r N : ℝ≥0) (J : Prizes) (z : Tile) (u : Option ℝ) (a b : ℝ) :=
  SliceFault N J a b (testBand B r z) (A*beta r) (2*ξ*beta r) (threshold r u)

theorem detect (hr : 0 < (r:ℝ)) (hh : 0 < h) (hh' : h ≤ 1/1000)
    (hd : 3*h ≤ δ) (hi : ∃ k : ℤ, h*r = k)
    (hF : ∀ i ∈ indices h, ∀ ⦃J⦄, J = e.A ∨ J = e.B →
      event B A ξ r N J z u (start (h*r) z i) (finish (h*r) z i) ⊆ F) :
    DetectsAt B A ξ h δ r N e z F u := by
  intro t ht
  let s := h*(r:ℝ)
  have hs : 0 < s := mul_pos hh hr
  have h (i : ℤ) (h' : i ∈ indices h)
      (he : finish s z i ≤ t-s ∨ t+s ≤ start s z i) :
      Detects B A ξ h r N e z F t (start s z i) (finish s z i) (threshold r u) :=
    ⟨(integer hi z i).1, (integer hi z i).2, le_add_of_nonneg_right hs.le, he, hF i h'⟩
  constructor
  · intro hu a b ha hab hb
    obtain ⟨i,h',hl,hu',he⟩ := separated hr hh hh' rfl ht ha hab hb
    refine ⟨_,_,hl,hu',?_⟩
    simpa only [hu,threshold,Option.map_none] using h i h' he
  intro w hw
  have hw' : u = some w := hw
  have h₀ := abs_le.mp ht
  have h₁ : s ≤ (r:ℝ)/1000 := by unfold s; linarith [mul_le_mul_of_nonneg_right hh' hr.le]
  have h₂ : 3*s ≤ δ*r := by unfold s; linarith [mul_le_mul_of_nonneg_right hd hr.le]
  obtain ⟨i,h',hp,hq⟩ := cover hr hh (show s = _ from rfl)
    (show z.1-5*(r:ℝ) ≤ t-3*s by linarith)
    (show t-s ≤ z.1+5*(r:ℝ) by linarith) (by linarith)
  refine ⟨start s z i,finish s z i,by linarith,by linarith,?_⟩
  simpa only [hw',threshold,Option.map_some] using h i h' (.inl hq)

end Panels

end
end KPZ.Response.Coordinates.Nest
