module

public import KPZ.Response.LateBoth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

variable {x y z : ℤ} {a b p f g w u v : List Move} {l r h k : History}

theorem exchange (hm : Meets x a y b r) :
    ∃ m n, Path r x m ∧ Path r y n ∧ endpoint x m = endpoint y b ∧
      endpoint y n = endpoint x a ∧ score m + score n = score a + score b := by
  obtain ⟨i,j,f,g,u,v,z,rfl,rfl,rfl,hf,hu,h₁,h₂,hg,hv⟩ := hm
  refine ⟨f++v,u++g,hf.append (by rwa [h₁]),hu.append (by rwa [h₂]),?_,?_,?_⟩
  · simp only [endpoint_append,h₁,h₂]
  · simp only [endpoint_append,h₁,h₂]
  · simp only [score_append]; omega

/-- An optimizer that meets another path on both sides of a cut supplies
a visit to its cut site without reducing the other path's score. -/
theorem switch (hs : Selected 0 0 (p++f++g++w) (l++h++k++r))
    (hp : Path l 0 p) (hw : Path r (endpoint (endpoint (endpoint 0 p) f) g) w)
    (h₁ : Meets (endpoint 0 p) f x u h)
    (h₂ : Meets (endpoint (endpoint 0 p) f) g (endpoint x u) v k) :
    ∃ m n, Path h x m ∧ endpoint x m = endpoint (endpoint 0 p) f ∧
      Path k (endpoint (endpoint 0 p) f) n ∧ endpoint (endpoint (endpoint 0 p) f) n =
        endpoint (endpoint x u) v ∧ score u + score v ≤ score m + score n := by
  obtain ⟨a,m,ha,hm,he,hm',hs₁⟩ := exchange h₁
  obtain ⟨n,b,hn,hb,hn',hb',hs₂⟩ := exchange h₂
  have h₃ := (hp.append ha).append (q := b) (s := k) (by rwa [endpoint_append,he])
  have h₄ := h₃.append (q := w) (s := r) (by rwa [endpoint_append,endpoint_append,he,hb'])
  have h₅ := h₄.le_best.trans_eq hs.free.1.symm
  refine ⟨m,n,hm,hm',hn,hn',?_⟩
  simp only [score_append] at h₅
  omega

variable {N : ℝ≥0} {A : ℝ} {ξ : Timeline} {B : Box}

def Middle (N : ℝ≥0) (A : ℝ) (ξ : Timeline) (B : Box) (x y : ℤ) (s : ℕ) :=
  ∃ p u v w, Path (ξ (0,N) B) 0 (p++u++v++w) ∧ High N A ξ (p++u++v++w) ∧
    Path (ξ (0,N/3) B) 0 p ∧ endpoint 0 p = x ∧ Path (ξ (N/3,pivot N) B) x u ∧
    Path (ξ (pivot N,N/2) B) (endpoint x u) v ∧ endpoint (endpoint x u) v = y ∧
    score u + score v = s

def Pass (h k : History) (x y : ℤ) (s : ℕ) (z : ℤ) :=
  ∃ m n, Path h x m ∧ endpoint x m = z ∧ Path k z n ∧ endpoint z n = y ∧ s ≤ score m + score n

theorem common_site (ha : Touches (N/3) (pivot N) N A ξ B)
    (hb : Touches (pivot N) (N/2) N A ξ B)
    (h₁ : ξ (0,pivot N) B = ξ (0,N/3) B ++ ξ (N/3,pivot N) B)
    (h₂ : ξ (0,N/2) B = ξ (0,pivot N) B ++ ξ (pivot N,N/2) B)
    (h₃ : ξ (0,N) B = ξ (0,N/2) B ++ ξ (N/2,N) B) :
    ∃ z, ∀ ⦃x y s⦄, Middle N A ξ B x y s →
      Pass (ξ (N/3,pivot N) B) (ξ (pivot N,N/2) B) x y s z := by
  obtain ⟨q,hq⟩ := selected_exists 0 0 (ξ (0,N) B)
  have ht := hq.1
  rw [h₃] at ht
  obtain ⟨a,w,rfl,ht,hw⟩ := ht.split
  rw [h₂] at ht
  obtain ⟨b,g,rfl,ht,hg⟩ := ht.split
  have ht' := ht
  rw [h₁] at ht
  obtain ⟨p,f,rfl,hp,hf⟩ := ht.split
  refine ⟨endpoint (endpoint 0 p) f,?_⟩
  rintro x y s ⟨i,u,v,l,hi,hH,hp',rfl,hu,hv,rfl,rfl⟩
  have hm₁ := ha (v := g++w) (g := v++l) (by rwa [← List.append_assoc])
    hp hf (by rwa [← List.append_assoc]) hp' hu (by rwa [← List.append_assoc])
  have hi' := hp'.append hu
  rw [← h₁] at hi'
  rw [← endpoint_append] at hv
  have hm₂ := hb hq ht' hg hi hi' hv hH
  rw [endpoint_append,endpoint_append] at hm₂
  rw [h₃,h₂,h₁] at hq
  rw [endpoint_append,endpoint_append] at hw
  exact switch hq hp hw hm₁ hm₂

end Late

end Response

end
end KPZ
