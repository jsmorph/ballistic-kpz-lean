module

public import KPZ.Response.GeometryMaximum
public import KPZ.ShortRows.Theorem

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

def site (i : Bool) : ℤ := if i then 1 else 0

/-- Scores are centered by the speed.  The reference on a suffix is
the score of the continuation of witness A from zero. -/
structure World (N : ℝ≥0) where
  c : Center
  e : Experiment
  y : Input
  ref : ℝ

variable {N r : ℝ≥0} {S : Set ℝ} {y z : Input} {a b d u v g l k t : ℝ}
    {x i j : ℤ} {w p f : List Move}

def Leg (y : Input) (a b : ℝ) (i j : ℤ) (g : ℝ) :=
  ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧ earned a b w = g

theorem Leg.concat (h : Leg y a b x i g) (h' : Leg y b d i j l)
    (hy : Coarse.Sound S y) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (hab : a ≤ b) (hbd : b ≤ d) : Leg y a d x j (g+l) := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  obtain ⟨p,hp,rfl,rfl⟩ := h'
  exact ⟨w++p,hy.concat ha hb hd hab hbd hw hp,endpoint_append ..,earned_append ..⟩

theorem Leg.split (h : Leg y a d x j g) (hy : Coarse.Sound S y)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (hab : a ≤ b) (hbd : b ≤ d) :
    ∃ i k l, Leg y a b x i k ∧ Leg y b d i j l ∧ g = k+l := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  obtain ⟨p,q,rfl,hp,hq⟩ := hy.split ha hd hb hab hbd hw
  exact ⟨_,_,_,⟨p,hp,rfl,rfl⟩,⟨q,hq,(endpoint_append ..).symm,rfl⟩,earned_append ..⟩

theorem Leg.zero (hy : Coarse.Sound S y) (ha : a ∈ S) (x : ℤ) : Leg y a a x x 0 :=
  ⟨[],hy.empty _ ha,rfl,by simp [earned,score]⟩

theorem Leg.read_eq (h : Leg y a b i j g) (he : read y a b = read z a b) :
    Leg z a b i j g := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  exact ⟨w,he ▸ hw,rfl,rfl⟩

namespace World

variable (A : World N)

def J (b : Bool) := if b then A.e.B else A.e.A

theorem prize (b : Bool) : A.J b = A.e.A ∨ A.J b = A.e.B := by
  cases b <;> simp [J]

abbrev first := -A.c.2
abbrev last := (N:ℝ)-A.c.2
abbrev beginSite (b : Bool) := source (A.J b) A.c
def level (b : Bool) := Geometry.value (A.J b) N A.c A.y

def Front (b : Bool) (y : Input) (a : ℝ) (x : ℤ) (g : ℝ) :=
  ∃ i ∈ (A.J b).indices, ∃ p, Segment (read y A.first a) (A.beginSite b i) p ∧
    endpoint (A.beginSite b i) p = x ∧ (A.J b).reward i + earned A.first a p - A.level b + A.ref = g

def Back (y : Input) (a : ℝ) (x : ℤ) (g : ℝ) :=
  ∃ p, Segment (read y a A.last) x p ∧ earned a A.last p - A.ref = g

abbrev At (S : Set ℝ) (y : Input) := Annulus.Sampled (horizons S A.c N) y

structure Room (r : ℝ≥0) : Prop where
  left : A.first ≤ -8*r
  right : 8*(r:ℝ) ≤ A.last

variable {A} {m : Bool}

theorem Front.read_eq (h : A.Front m y a x g) (he : read y A.first a = read z A.first a) :
    A.Front m z a x g := by
  obtain ⟨i,hi,p,hp,rfl,rfl⟩ := h
  exact ⟨i,hi,p,he ▸ hp,rfl,rfl⟩

theorem Back.read_eq (h : A.Back y a x g) (he : read y a A.last = read z a A.last) :
    A.Back z a x g := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,he ▸ hp,rfl⟩

theorem Front.extend (h : A.Front m y a x g) (hf : Leg y a b x i l)
    (hy : A.At S y) (ha : a ∈ S) (hb : b ∈ S) (hu : A.first ≤ a) (hab : a ≤ b) :
    A.Front m y b i (g+l) := by
  obtain ⟨j,hj,p,hp,rfl,rfl⟩ := h
  obtain ⟨f,hf,rfl,rfl⟩ := hf
  refine ⟨j,hj,p++f,hy.concat (horizons_start _ _ _) (horizons_subset _ _ _ ha)
    (horizons_subset _ _ _ hb) hu hab hp hf,endpoint_append ..,?_⟩
  rw [earned_append _ a]
  ring

theorem Back.extend (h : A.Back y b i g) (hf : Leg y a b x i l)
    (hy : A.At S y) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hv : b ≤ A.last) :
    A.Back y a x (l+g) := by
  obtain ⟨f,hf,rfl,rfl⟩ := hf
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨f++p,hy.concat (horizons_subset _ _ _ ha)
    (horizons_subset _ _ _ hb) (horizons_stop _ _ _) hab hv hf hp,?_⟩
  rw [earned_append _ b]
  ring

theorem Front.split (h : A.Front m y b i g) (hy : A.At S y)
    (ha : a ∈ S) (hb : b ∈ S) (hu : A.first ≤ a) (hab : a ≤ b) :
    ∃ x k l, A.Front m y a x k ∧ Leg y a b x i l ∧ g = k+l := by
  obtain ⟨j,hj,p,hp,rfl,rfl⟩ := h
  obtain ⟨f,q,rfl,hf,hq⟩ := hy.split (horizons_start _ _ _) (horizons_subset _ _ _ hb)
    (horizons_subset _ _ _ ha) hu hab hp
  refine ⟨_,_,_,⟨j,hj,f,hf,rfl,rfl⟩,⟨q,hq,(endpoint_append ..).symm,rfl⟩,?_⟩
  rw [earned_append _ a]
  ring

theorem Back.split (h : A.Back y a x g) (hy : A.At S y)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hv : b ≤ A.last) :
    ∃ i k l, Leg y a b x i k ∧ A.Back y b i l ∧ g = k+l := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨f,q,rfl,hf,hq⟩ := hy.split (horizons_subset _ _ _ ha) (horizons_stop _ _ _)
    (horizons_subset _ _ _ hb) hab hv hp
  refine ⟨_,_,_,⟨f,hf,rfl,rfl⟩,⟨q,hq,rfl⟩,?_⟩
  rw [earned_append _ b]
  ring

theorem Front.finish (h : A.Front m y a x g) (h' : A.Back y a x l)
    (hy : A.At S y) (ha : a ∈ S) (hu : A.first ≤ a) (hv : a ≤ A.last) :
    ∃ i ∈ (A.J m).indices, ∃ w, Segment (read y A.first A.last) (A.beginSite m i) w ∧
      total (A.J m) N A.c i w - A.level m = g+l ∧
      Position y A.first (A.beginSite m i) w a x := by
  obtain ⟨i,hi,p,hp,rfl,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := h'
  refine ⟨i,hi,p++f,hy.concat (horizons_start _ _ _) (horizons_subset _ _ _ ha)
    (horizons_stop _ _ _) hu hv hp hf,?_,p,f,rfl,hp,rfl⟩
  unfold total
  rw [earned_append _ a]
  unfold first last
  ring

theorem Front.through (h : A.Front m y a x g) (hw : Segment (read y a b) x w)
    (h' : A.Back y b (endpoint x w) l) (hy : A.At S y) (ha : a ∈ S) (hb : b ∈ S)
    (hu : A.first ≤ a) (hab : a ≤ b) (hv : b ≤ A.last) :
    ∃ i ∈ (A.J m).indices, ∃ v, Segment (read y A.first A.last) (A.beginSite m i) v ∧
      total (A.J m) N A.c i v - A.level m = g+earned a b w+l ∧
      Coarse.Part y A.first a b A.last (A.beginSite m i) v x w ∧
      Position y A.first (A.beginSite m i) v a x ∧
      Position y A.first (A.beginSite m i) v b (endpoint x w) := by
  obtain ⟨i,hi,p,hp,rfl,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := h'
  have hpw := hy.concat (horizons_start _ _ _) (horizons_subset _ _ _ ha)
    (horizons_subset _ _ _ hb) hu hab hp hw
  refine ⟨i,hi,p++w++f,hy.concat (horizons_start _ _ _) (horizons_subset _ _ _ hb)
    (horizons_stop _ _ _) (hu.trans hab) hv hpw (by rwa [endpoint_append]),?_,
    ⟨p,f,rfl,hp,rfl,hw,hf⟩,⟨p,w++f,List.append_assoc ..,hp,rfl⟩,
    p++w,f,rfl,hpw,endpoint_append ..⟩
  unfold total
  rw [earned_append _ b,earned_append _ a]
  unfold first last
  ring

theorem Front.bound (h : A.Front m A.y a x g) (h' : A.Back A.y a x l)
    (hy : A.At S A.y) (ha : a ∈ S) (hu : A.first ≤ a) (hv : a ≤ A.last)
    (hm : Maximal (A.J m) N A.c A.y t) : g+l ≤ 0 := by
  obtain ⟨i,hi,_,hw,he,_⟩ := h.finish h' hy ha hu hv
  rw [← he]
  exact sub_nonpos.mpr (hm.upper hi hw)

theorem Front.option (h : A.Front m A.y 0 i g) (h' : A.Back A.y 0 j l) {k : ℕ}
    (hk : Allowed 0 i j k) (hm : Maximal (A.J m) N A.c A.y t) : g+k+l ≤ t := by
  obtain ⟨b,hb,p,hp,rfl,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := h'
  unfold level first last
  linarith only [hm.option hb hp hk hw]

end World

end
end KPZ.Matching
