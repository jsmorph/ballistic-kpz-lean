module

public import KPZ.Response.BandOverlap

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {S : Set ℝ} {y : Input} {B D : Box} {u v a b c d p q H : ℝ}
    {x z i j : ℤ} {w t r s : List Move}

def Through (y : Input) (B : Box) (a p q b : ℝ) (x : ℤ) (w : List Move)
    (i : ℤ) (r : List Move) : Prop :=
  ∃ l f, w = l++r++f ∧ Path (read y a p B) x l ∧ endpoint x l = i ∧
    Path (read y p q B) i r ∧ Path (read y q b B) (endpoint i r) f

theorem Through.middle (h : Through y B a p q b x w i r) : Path (read y p q B) i r := by
  obtain ⟨_,_,_,_,_,he,_⟩ := h
  exact he

theorem Through.retain (h : Through y B a p q b x w i r) {e : History} (hp : Path e i r) :
    Path (read y a p B ++ e ++ read y q b B) x w := by
  obtain ⟨l,f,rfl,hl,rfl,_,hf⟩ := h
  exact (hl.append hp).append (by rwa [endpoint_append])

theorem Mesh.through (hm : Mesh S y) (ha : a ∈ S) (hp : p ∈ S) (hq : q ∈ S) (hb : b ∈ S)
    (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (h : Path (read y a b B) x w) : ∃ i r, Through y B a p q b x w i r := by
  rw [hm.append ha hq hb (hap.trans hpq) hqb,hm.append ha hp hq hap hpq] at h
  obtain ⟨l,f,rfl,hl,hf⟩ := h.split
  obtain ⟨g,r,rfl,hg,hr⟩ := hl.split
  exact ⟨_,r,g,f,rfl,hg,rfl,hr,by rwa [endpoint_append] at hf⟩

theorem common.shared (h : common u v D H y) (hy : Regular y) (hB : B ⊆ D)
    (ha : u ≤ a) (hb : b ≤ v) (hc : u ≤ c) (hd : d ≤ v)
    (hp : p = max a c) (hq : q = min b d) (hpq : p ≤ q)
    (hx : x ∈ B) (hw : endpoint x w ∈ B) (h₁ : H ≤ earned a b w)
    (hz : z ∈ B) (ht : endpoint z t ∈ B) (h₂ : H ≤ earned c d t)
    (hr : Through y B a p q b x w i r) (hs : Through y B c p q d z t j s) :
    Rings.Shared i r j s (read y p q B) := by
  by_contra hn
  obtain ⟨e,f,he,hr',hs'⟩ := Rings.separate_paths hr.middle hs.middle hn
  unfold earned at h₁ h₂
  exact h.no_split hy hB ha hb hc hd hp hq hpq he
    ⟨x,w,hr.retain hr',hx,hw,by linarith⟩ ⟨z,t,hs.retain hs',hz,ht,by linarith⟩

/-- Two high paths, even on different subintervals, use a common
occurrence of a ring in the overlap. -/
theorem common.paths (h : common u v D H y) (hy : Regular y) (hm : Mesh S y)
    (hB : B ⊆ D) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hu : u ≤ a) (hab : a ≤ b) (hv : b ≤ v) (hu' : u ≤ c) (hcd : c ≤ d) (hv' : d ≤ v)
    (hx : x ∈ B) (hw : endpoint x w ∈ B) (h₁ : H ≤ earned a b w)
    (hz : z ∈ B) (ht : endpoint z t ∈ B) (h₂ : H ≤ earned c d t)
    (h₃ : Path (read y a b B) x w) (h₄ : Path (read y c d B) z t) :
    max a c < min b d ∧ ∃ i r j s,
      Through y B a (max a c) (min b d) b x w i r ∧
      Through y B c (max a c) (min b d) d z t j s ∧
      Rings.Shared i r j s (read y (max a c) (min b d) B) := by
  have h₅ := h.overlap hy hB hB hu hab hv hu' hcd hv'
    ⟨x,w,h₃,hx,hw,by unfold earned at h₁; linarith⟩
    ⟨z,t,h₄,hz,ht,by unfold earned at h₂; linarith⟩
  have hp : max a c ∈ S := (max_choice a c).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hc)
  have hq : min b d ∈ S := (min_choice b d).elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ hd)
  obtain ⟨i,r,hr⟩ := hm.through ha hp hq hb (le_max_left _ _) h₅.le (min_le_left _ _) h₃
  obtain ⟨j,s,hs⟩ := hm.through hc hp hq hd (le_max_right _ _) h₅.le (min_le_right _ _) h₄
  exact ⟨h₅,i,r,j,s,hr,hs,h.shared hy hB hu hv hu' hv' rfl rfl h₅.le hx hw h₁ hz ht h₂ hr hs⟩

end Band

end Coordinates

end Response

end
end KPZ
