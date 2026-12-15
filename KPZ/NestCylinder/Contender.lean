module

public import KPZ.NestCylinder.Faces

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

theorem faces_bound (h : Annulus.Sampled S y) (h₀ : 0 ∈ S) (hN : (N:ℝ) ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ha₀ : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N)
    (hp : ∀ k, FiniteDepth p k) (hq : ∀ k, FiniteDepth q k)
    (hp' : read y 0 a = p) (hq' : read y b N = q) (E : Box) (J : Prizes) :
    (faces J E p q hp hq).maximum (read y a b E) ≤ J.free (read y 0 N) - baseline J := by
  subst p q
  apply Prices.upper (sub_nonneg.mpr (baseline_le _ _))
  rintro _ f _ ⟨hz,i,hi,g,k,hg,rfl,hk,rfl⟩ hf
  have h₁ := extend (h.reg.consistent a b) hf hz
  rw [← endpoint_append] at hk
  have h₂ := h.concat h₀ hb hN (ha₀.trans hab) hbN (h.concat h₀ ha hb ha₀ hab hg h₁) hk
  have h₃ := (h.valid h₀ hN N.coe_nonneg J).bound i _ ⟨hi,h₂,Set.mem_univ _⟩
  simp only [Coarse.Problem.total,Annulus.objective,Band.earned,score_append,Nat.cast_add] at h₃
  linarith only [h₃]

theorem faces_near (h : Annulus.Sampled S y) (h₀ : 0 ∈ S) (hN : (N:ℝ) ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ha₀ : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N)
    (hp : ∀ k, FiniteDepth p k) (hq : ∀ k, FiniteDepth q k)
    (hp' : read y 0 a = p) (hq' : read y b N = q)
    (hn : (Annulus.objective J N).Near y L i v)
    (hw : Coarse.Part y 0 a b N (J.site i) v x f) (he : inside E x f) :
    Cylinder.Near (faces J E p q hp hq) (read y a b E) L x f := by
  have hm := faces_bound h h₀ hN ha hb ha₀ hab hbN hp hq hp' hq' E J
  subst p q
  obtain ⟨g,k,rfl,hg,rfl,hf,hk⟩ := hw
  refine ⟨hf.at_box (h.reg.consistent _ _) he,
    J.reward i + score g + score k - baseline J,
    ⟨he.endpoint_mem,i,hn.1.1,g,k,hg,rfl,hk,rfl⟩,hm.trans ?_⟩
  have h₁ := hn.2
  simp only [Coarse.Problem.total,Annulus.objective,Band.earned,score_append,Nat.cast_add] at h₁
  linarith only [h₁]

end
end Nest

end Coordinates

end Response

end KPZ
