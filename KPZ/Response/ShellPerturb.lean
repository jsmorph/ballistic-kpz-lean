module

public import KPZ.Response.ShellReplace

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

variable {g : Descent} {d : ComparisonData} {n : ℕ} {r : ℝ≥0}
    {a b u v A B C M ε δ : ℝ} {S T : Set ℝ} {y : Input} {i j x z : ℤ} {w : List Move}

theorem Trimmed.replace (h : Trimmed g d n S y r B M a b i w)
    (hy : Test d S y r) (he : endpoint i w = j) (hδ : δ ≤ g.low n/4)
    (hr : Replace g d n S y r B M ε δ) (hv : Wide S r u v)
    (ha : |u-a| ≤ δ*r) (hb : |v-b| ≤ δ*r)
    (hx : NearZero r B x) (hz : NearZero r B z)
    (hi : |(x:ℝ)-i| ≤ δ*spatialWidth r) (hj : |(z:ℝ)-j| ≤ δ*spatialWidth r) :
    ∃ t, Segment (read y u v) x t ∧ endpoint x t = z ∧ earned a b w - ε*beta r ≤ earned u v t := by
  obtain ⟨c,e,p,q,t,rfl,h₀,hp,hq,ht⟩ := h
  rw [endpoint_append,endpoint_append] at he
  have h₁ := mul_le_mul_of_nonneg_right hδ r.coe_nonneg
  have h₂ : u ≤ c := by linarith only [h₁,hp.time,hp.length_ge,(abs_le.mp ha).2]
  have h₃ : e ≤ v := by linarith only [h₁,ht.time,ht.length_ge,(abs_le.mp hb).1]
  have h₄ := hv.sub hv.left hp.right le_rfl h₂ (h₀.trans h₃)
  have h₅ := hv.sub ht.left hv.right (h₂.trans h₀) h₃ le_rfl
  obtain ⟨f,hf,hf',hf''⟩ := hr hp h₄ (by rwa [sub_sub_sub_cancel_left,abs_sub_comm]) hx
    hp.boxed.finish (by rwa [sub_sub_sub_cancel_left,abs_sub_comm])
  obtain ⟨s,hs,hs',hs''⟩ := hr ht h₅ (by rwa [sub_sub_sub_cancel_right]) ht.boxed.start hz
    (by rwa [sub_sub_sub_cancel_right,he])
  have hc := hy.sampled.concat hv.left hp.right ht.left h₂ h₀ hf
    (show Segment (read y c e) (endpoint x f) q by rwa [hf'])
  have hd := hy.sampled.concat hv.left ht.left hv.right (h₂.trans h₀) h₃ hc
    (show Segment (read y e v) (endpoint x (f++q)) s by rwa [endpoint_append,hf'])
  refine ⟨f++q++s,hd,by rwa [endpoint_append,endpoint_append,hf'],?_⟩
  rw [earned_append a e b,earned_append a c e,earned_append u e v,earned_append u c e]
  linarith only [hf'',hs'']

def Perturb (S : Set ℝ) (y : Input) (r : ℝ≥0) (B C ε δ : ℝ) :=
  ∀ ⦃a b u v⦄, Wide S r a b → Wide S r u v → (r:ℝ)/32 ≤ b-a →
    |u-a| ≤ δ*r → |v-b| ≤ δ*r →
    ∀ ⦃i j x z⦄, NearZero r B i → NearZero r B j → NearZero r B x → NearZero r B z →
    |(x:ℝ)-i| ≤ δ*spatialWidth r → |(z:ℝ)-j| ≤ δ*spatialWidth r →
    ∀ ⦃w⦄, Segment (read y a b) i w → endpoint i w = j →
    Connect y r C u v x z (earned a b w - ε*beta r)

theorem perturb (he : d.ε = g.ε) (hC : 0 < C) (B A : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℝ≥0 in atTop,
      ∀ {T y}, Test d (Band.cuts T) y r → Compact (Band.cuts T) y r B A C →
        Perturb (Band.cuts T) y r B C ε δ := by
  obtain ⟨M,_,hM⟩ := all_trims he hC
  obtain ⟨n,δ,hδ,h₀,h₁⟩ := Shell.replace g d hC.le M hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hM n,h₁] with r ht hr T y hy hc a b u v h h' h₂ ha hb
    i j x z hi hj hx hz hi' hj' w hw hw'
  obtain ⟨p,hp,hp',hp''⟩ := optimal hy hc h h₂ hi hj
  have h₃ := hp.best hw (hw'.trans hp'.symm)
  obtain ⟨q,hq,hq',hq''⟩ := (ht hy hp h₂).replace hy hp' h₀ (hr hy) h' ha hb
    (hx.mono hy.positive hc.inside) (hz.mono hy.positive hc.inside) hi' hj'
  exact ⟨q,hq,hq',by linarith only [h₃,hq''],hc.range h' hq (.inl hx)
    (by linarith only [hp'',hq'',mul_le_mul_of_nonneg_right hε' (beta_pos r).le])⟩

end Shell

end Coordinates

end Response

end
end KPZ
