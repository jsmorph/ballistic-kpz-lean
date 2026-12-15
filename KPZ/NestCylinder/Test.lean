module

public import KPZ.NestCylinder.Contender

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
variable {S : Set ℝ} {y : Input} {p q : Slice} {x i : ℤ} {v f : List Move}

def test (P : Prices) (B : Box) (Z L : ℝ) : Option ℝ → Set History
  | none => Cylinder.disjointPaths P B Z L
  | some W => Prod.mk [] ⁻¹' Cylinder.spread P B Z L W

theorem test_of_fault (h : Annulus.Sampled S y) (h₀ : 0 ∈ S) (hN : (N:ℝ) ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ha₀ : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N)
    (hp : ∀ k, FiniteDepth p k) (hq : ∀ k, FiniteDepth q k)
    (hp' : read y 0 a = p) (hq' : read y b N = q) (he : B ⊆ E)
    (hf : y ∈ SliceFault N J a b B A L u) :
    read y a b E ∈ test (faces J E p q hp hq) B (speed*(b-a)-A) L u := by
  obtain ⟨i,v,j,w,x,f,z,g,hi,hj,hf,hg,hx,hz,h₁,h₂,ht⟩ := hf
  have hx' := inside.of_visits fun _ hv => he (hv.mem hx)
  have hz' := inside.of_visits fun _ hv => he (hv.mem hz)
  have h₃ := faces_near h h₀ hN ha hb ha₀ hab hbN hp hq hp' hq' hi hf hx'
  have h₄ := faces_near h h₀ hN ha hb ha₀ hab hbN hp hq hp' hq' hj hg hz'
  unfold Band.earned at h₁ h₂
  have h₅ : speed*(b-a)-A ≤ score f := by linarith only [h₁]
  have h₆ : speed*(b-a)-A ≤ score g := by linarith only [h₂]
  cases u with
  | none => exact ⟨x,f,z,g,h₃,hx,h₅,h₄,hz,h₆,
      Coarse.Apart.box ht (h.reg.consistent _ _) hx' hz'⟩
  | some W =>
    exact ⟨x,z,⟨x,[],f,.nil _,rfl,h₃.path,h₃,hx,h₅⟩,⟨z,[],g,.nil _,rfl,h₄.path,h₄,hz,h₆⟩,ht⟩

theorem test_small (hD : 0 ≤ D) (A : ℝ) (u : Option ℝ) (hu : ∀ w ∈ u, 0 < w) (he : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ c B E,
      Cylinder.InBand B r c D → Cylinder.margin r B E →
      ∀ P L, 0 < L → L ≤ σ*beta r →
      historyLaw E r (test P B (speed*r-A*beta r) L (u.map (·*spatialWidth r))) ≤
        ENNReal.ofReal ε := by
  cases u with
  | none =>
    obtain ⟨σ,hσ,h⟩ := Cylinder.meeting hD A he
    refine ⟨σ,hσ,?_⟩
    filter_upwards [h] with r hr c B E hB hE P L hL hl
    have h₁ := ENNReal.ofReal_le_ofReal (hr c B E hB hE P L hL hl)
    rw [ofReal_measureReal] at h₁
    exact h₁
  | some W =>
    obtain ⟨σ,hσ,h⟩ := Cylinder.diameter hD A (by norm_num : (0:ℝ)<1) (hu W rfl) he
    refine ⟨σ,hσ,?_⟩
    filter_upwards [h] with r hr c B E hB hE P L hL hl
    have h₁ := ENNReal.ofReal_le_ofReal (hr 0 (by simp) c B E hB hE P L hl)
    rw [ofReal_measureReal,historyLaw_zero,tsub_zero,Measure.dirac_prod,
      Measure.map_apply (show Measurable (Prod.mk ([] : History) : History → _) by fun_prop) MeasurableSet.of_discrete] at h₁
    exact h₁

end
end Nest

end Coordinates

end Response

end KPZ
