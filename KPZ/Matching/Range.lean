module

public import KPZ.Matching.Pieces

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Response.Coordinates.Coarse

variable {N r : ℝ≥0} {S : Set ℝ} {y z : Input} {a b d u v g l k t D E : ℝ}
    {x i j : ℤ} {w p f : List Move} {A : World N} {m : Bool}

def Bounded (y : Input) (r : ℝ≥0) (D a b : ℝ) (i j : ℤ) (g : ℝ) :=
  ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧ earned a b w = g ∧ Boxed r D i w

theorem Bounded.mono (h : Bounded y r D a b i j g) (hr : 0 < r) (hle : D ≤ E) :
    Bounded y r E a b i j g := by
  obtain ⟨w,hw,rfl,rfl,hb⟩ := h
  exact ⟨w,hw,rfl,rfl,hb.mono hr hle⟩

theorem Bounded.leg (h : Bounded y r D a b i j g) : Leg y a b i j g := by
  obtain ⟨w,hw,rfl,rfl,_⟩ := h
  exact ⟨w,hw,rfl,rfl⟩

theorem Bounded.concat (h : Bounded y r D a b x i g) (h' : Bounded y r D b d i j l)
    (hy : Sound S y) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (hab : a ≤ b) (hbd : b ≤ d) : Bounded y r D a d x j (g+l) := by
  obtain ⟨w,hw,rfl,rfl,h₁⟩ := h
  obtain ⟨p,hp,rfl,rfl,h₂⟩ := h'
  exact ⟨w++p,hy.concat ha hb hd hab hbd hw hp,endpoint_append ..,earned_append ..,h₁.append h₂⟩

theorem bounded_of_connect (h : Connect y r D a b i j g) :
    ∃ l, Bounded y r D a b i j l ∧ g ≤ l := by
  obtain ⟨w,hw,rfl,hg,hb⟩ := h
  exact ⟨_,⟨w,hw,rfl,rfl,hb⟩,hg⟩

namespace World

def SafeFront (A : World N) (m : Bool) (r : ℝ≥0) (D a : ℝ) (x : ℤ) (g : ℝ) :=
  ∃ i k l, A.Front m A.y (-8*r) i k ∧ Bounded A.y r D (-8*r) a i x l ∧ g = k+l

def SafeBack (A : World N) (r : ℝ≥0) (D a : ℝ) (x : ℤ) (g : ℝ) :=
  ∃ i k l, Bounded A.y r D a (8*r) x i k ∧ A.Back A.y (8*r) i l ∧ g = k+l

theorem SafeFront.front (h : A.SafeFront m r D a x g) (hy : A.At S A.y)
    (hm : A.Room r) (hs : -8*(r:ℝ) ∈ S) (ha : a ∈ S) (hu : -8*(r:ℝ) ≤ a) :
    A.Front m A.y a x g := by
  obtain ⟨i,k,l,h₁,h₂,rfl⟩ := h
  exact h₁.extend h₂.leg hy hs ha hm.left hu

theorem SafeBack.back (h : A.SafeBack r D a x g) (hy : A.At S A.y)
    (hm : A.Room r) (hs : 8*(r:ℝ) ∈ S) (ha : a ∈ S) (hu : a ≤ 8*(r:ℝ)) :
    A.Back A.y a x g := by
  obtain ⟨i,k,l,h₁,h₂,rfl⟩ := h
  exact h₂.extend h₁.leg hy ha hs hu hm.right

theorem SafeFront.extend (h : A.SafeFront m r D a x g)
    (hf : Bounded A.y r D a b x i l) (hy : Sound S A.y)
    (hs : -8*(r:ℝ) ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hu : -8*(r:ℝ) ≤ a) (hab : a ≤ b) :
    A.SafeFront m r D b i (g+l) := by
  obtain ⟨j,k,t,h₁,h₂,rfl⟩ := h
  exact ⟨_,_,_,h₁,h₂.concat hf hy hs ha hb hu hab,add_assoc ..⟩

theorem SafeBack.extend (h : A.SafeBack r D b i g)
    (hf : Bounded A.y r D a b x i l) (hy : Sound S A.y)
    (ha : a ∈ S) (hb : b ∈ S) (hs : 8*(r:ℝ) ∈ S) (hab : a ≤ b) (hv : b ≤ 8*(r:ℝ)) :
    A.SafeBack r D a x (l+g) := by
  obtain ⟨j,k,t,h₁,h₂,rfl⟩ := h
  exact ⟨_,_,_,hf.concat h₁ hy ha hb hs hab hv,h₂,(add_assoc ..).symm⟩

theorem SafeFront.finish (h : A.SafeFront m r D a x g) (h' : A.SafeBack r D a x l)
    (hy : A.At S A.y) (hm : A.Room r) (hs : -8*(r:ℝ) ∈ S) (ha : a ∈ S)
    (ht : 8*(r:ℝ) ∈ S) (hu : -8*(r:ℝ) ≤ a) (hv : a ≤ 8*(r:ℝ)) :
    ∃ i ∈ (A.J m).indices, ∃ w, Segment (read A.y A.first A.last) (A.beginSite m i) w ∧
      total (A.J m) N A.c i w - A.level m = g+l ∧
      Position A.y A.first (A.beginSite m i) w a x ∧
      Restricted A.y A.c N r D (A.beginSite m i) w := by
  obtain ⟨_,k,t,hp,⟨f,hf,rfl,rfl,h₁⟩,rfl⟩ := h
  obtain ⟨_,s,o,⟨w,hw,rfl,rfl,h₂⟩,hq,rfl⟩ := h'
  obtain ⟨i,hi,p,hp,rfl,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := hq
  have hb := horizons_subset S A.c N
  have hc := hy.concat (hb hs) (hb ha) (hb ht) hu hv hf hw
  have hpf := hy.concat (horizons_start _ _ _) (hb hs) (hb ha) hm.left hu hp hf
  have hpw := hy.concat (horizons_start _ _ _) (hb hs) (hb ht) hm.left (hu.trans hv) hp hc
  refine ⟨i,hi,p++(f++w)++q,hy.concat (horizons_start _ _ _) (hb ht) (horizons_stop _ _ _)
    (hm.left.trans (hu.trans hv)) hm.right hpw (by simpa only [endpoint_append] using hq),?_,
    ⟨p++f,w++q,by simp,hpf,endpoint_append ..⟩,_,f++w,⟨p,q,rfl,hp,rfl,hc,
      by simpa only [endpoint_append] using hq⟩,h₁.append h₂⟩
  unfold total
  rw [earned_append _ (8*(r:ℝ)),earned_append _ (-8*(r:ℝ)),earned_append _ a]
  unfold first last
  ring

end World

end
end KPZ.Matching
