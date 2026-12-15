module

public import KPZ.Response.LateSwitch
public import KPZ.Response.AnnulusSeam

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Coordinates Annulus

variable {N : ℝ≥0} {A a b : ℝ} {ξ : Timeline} {B : Box}
    {J : Prizes} {e : Experiment} {x z : ℤ}

def Through (N : ℝ≥0) (A : ℝ) (ξ : Timeline) (B : Box) (a : ℝ) (J : Prizes) (x : ℤ) :=
  ∃ i p y w s, i ∈ J.indices ∧ Path (ξ (0,N/3) B) (J.site i) p ∧
    Path (ξ (N/2,a) B) y w ∧ endpoint y w = x ∧ Middle N A ξ B (endpoint (J.site i) p) y s ∧
    J.arrive x (ξ (0,a)) ≤ ↑((score p:ℝ) + s + score w + J.reward i)

def Visit (N : ℝ≥0) (ξ : Timeline) (B : Box) (a : ℝ) (J : Prizes) (x z : ℤ) :=
  ∃ i u v, i ∈ J.indices ∧ Path (ξ (0,pivot N) B) (J.site i) u ∧ endpoint (J.site i) u = z ∧
    Path (ξ (pivot N,a) B) z v ∧ endpoint z v = x ∧
    J.arrive x (ξ (0,a)) ≤ ↑((score u:ℝ)+score v+J.reward i)

theorem Through.visit (h : Through N A ξ B a J x)
    (h₁ : ξ (0,pivot N) B = ξ (0,N/3) B ++ ξ (N/3,pivot N) B)
    (h₂ : ξ (pivot N,a) B = ξ (pivot N,N/2) B ++ ξ (N/2,a) B)
    (hz : ∀ ⦃x y s⦄, Middle N A ξ B x y s →
      Pass (ξ (N/3,pivot N) B) (ξ (pivot N,N/2) B) x y s z) :
    Visit N ξ B a J x z := by
  obtain ⟨i,p,y,w,s,hi,hp,hw,hw',hm,hs⟩ := h
  obtain ⟨m,n,hm,he,hn,hf,hs'⟩ := hz hm
  refine ⟨i,p++m,n++w,hi,by rw [h₁]; exact hp.append hm,by rwa [endpoint_append],
    ?_,by rwa [endpoint_append,hf],hs.trans (WithBot.coe_le_coe.mpr ?_)⟩
  · rw [h₂]
    exact hn.append (by rwa [hf])
  simp only [score_append,Nat.cast_add]
  linarith only [show (s:ℝ) ≤ score m + (score n:ℝ) by exact_mod_cast hs']

theorem excludes (hs : e.Seam x b (ξ (0,a))) (hd : ∀ z, FiniteDepth (ξ (0,a)) z)
    (he : ξ (0,a) B = ξ (0,pivot N) B ++ ξ (pivot N,a) B)
    (hA : Visit N ξ B a e.A x z) (hB : Visit N ξ B a e.B (x+1) z) : False := by
  obtain ⟨i,u,v,hi,hu,hu',hv,hv',h₁⟩ := hA
  obtain ⟨j,f,g,hj,hf,hf',hg,hg',h₂⟩ := hB
  have hp : Path (ξ (0,a) B) (e.A.site i) (u++g) := by
    rw [he]
    exact hu.append (by rwa [hu'])
  have hq : Path (ξ (0,a) B) (e.B.site j) (f++v) := by
    rw [he]
    exact hf.append (by rwa [hf'])
  have h₃ := path_offer (x := x+1) hi (hd _) hp (by rwa [endpoint_append,hu'])
  have h₄ := path_offer (x := x) hj (hd _) hq (by rwa [endpoint_append,hf'])
  have h₅ := (lt_of_le_of_lt h₃ hs.2).trans_le (add_le_add_left h₂ (↑b : WithBot ℝ))
  have h₆ := (lt_of_le_of_lt (add_le_add_left h₄ (↑b : WithBot ℝ)) hs.1).trans_le h₁
  simp only [← WithBot.coe_add,WithBot.coe_lt_coe,score_append,Nat.cast_add] at h₅ h₆
  linarith only [h₅,h₆]

variable {S : Set ℝ} {y : Input}

theorem impossible (hy : Sampled S y) (h₀ : 0 ∈ S) (h₃ : (N:ℝ)/3 ∈ S)
    (hp : (pivot N:ℝ) ∈ S) (h₂ : (N:ℝ)/2 ∈ S) (ha : a ∈ S) (hN : (N:ℝ) ∈ S)
    (ht : (N:ℝ)/2 ≤ a) (hs : e.Seam x b (read y 0 a))
    (h : Both N A (timeline y))
    (hA : ∀ᶠ B in atTop, Through N A (timeline y) B a e.A x)
    (hB : ∀ᶠ B in atTop, Through N A (timeline y) B a e.B (x+1)) : False := by
  have hn := N.coe_nonneg
  have hn₁ : (N:ℝ)/3 ≤ pivot N := by rw [pivot]; push_cast; linarith
  have hn₂ : (pivot N:ℝ) ≤ N/2 := by rw [pivot]; push_cast; linarith
  obtain ⟨B,⟨h₁,h₂'⟩,hA,hB⟩ := (h.and_eventually (hA.and hB)).exists
  have he := (hy.mesh.append h₀ h₃ hp (by positivity) hn₁ B)
  have hf := (hy.mesh.append hp h₂ ha hn₂ ht B)
  obtain ⟨z,hz⟩ := common_site h₁ h₂' he
    (hy.mesh.append h₀ hp h₂ (pivot N).coe_nonneg hn₂ B)
    (hy.mesh.append h₀ h₂ hN (by positivity) (by linarith) B)
  exact excludes (N := N) (B := B) (ξ := timeline y) hs (hy.depth _ h₀ _ ha)
    (hy.mesh.append h₀ hp ha (pivot N).coe_nonneg (hn₂.trans ht) B)
    (hA.visit he hf hz) (hB.visit he hf hz)

end Late

end Response

end
end KPZ
