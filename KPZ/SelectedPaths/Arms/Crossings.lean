module

public import KPZ.SelectedPaths.Arms.Wall

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}

def Link (c : Setup) (i k : ℤ) (d e : Wall g) (ω η : Inputs)
    (u v : Vertex) (q : ℝ) (p : List Vertex) :=
  d.Hit c i k ω u ∧ e.Hit c (i+1) k η v ∧
  c.Follows ω (d.tag c i k u ω) (e.tag c (i+1) k v η) q p ∧
  ∀ w ∈ u::p, Sharp.band g c k w

def quotes (c : Setup) (i k : ℤ) (d e : Wall g) (ω η : Inputs) : Set ℝ :=
  {q | ∃ u v p, Link c i k d e ω η u v q p}

def minimum (c : Setup) (i k : ℤ) (d e : Wall g) (ω η : Inputs) :=
  sInf (quotes c i k d e ω η)

def clipped (c : Setup) (i k : ℤ) (d e : Wall g) (A B : ℝ) (ω η : Inputs) :=
  sInf (insert A (max (-B) '' quotes c i k d e ω η))

theorem clip_bounded (c : Setup) (i k : ℤ) (d e : Wall g) (A B : ℝ) (ω η : Inputs) :
    BddBelow (insert A (max (-B) '' quotes c i k d e ω η)) := by
  refine ⟨min A (-B),?_⟩
  rintro x (rfl|⟨q,_,rfl⟩)
  · exact min_le_left _ _
  exact (min_le_right _ _).trans (le_max_left _ _)

theorem clip_le (c : Setup) (i k : ℤ) (d e : Wall g) (A B : ℝ) (ω η : Inputs) :
    clipped c i k d e A B ω η ≤ A :=
  csInf_le (clip_bounded _ _ _ _ _ _ _ _ _) (Set.mem_insert _ _)

theorem clip_ge (ha : 0 ≤ A) (hb : 0 ≤ B) (c : Setup) (i k : ℤ) (d e : Wall g)
    (ω η : Inputs) : -B ≤ clipped c i k d e A B ω η := by
  apply le_csInf (Set.insert_nonempty _ _)
  rintro x (rfl|⟨q,_,rfl⟩)
  · exact (neg_nonpos.mpr hb).trans ha
  exact le_max_left _ _

theorem Link.le (h : Link c i k d e ω η u v q p) (A B : ℝ) :
    clipped c i k d e A B ω η ≤ max (-B) q :=
  csInf_le (clip_bounded _ _ _ _ _ _ _ _ _) (.inr ⟨q,⟨u,v,p,h⟩,rfl⟩)

theorem Link.last (h : Link c i k d e ω η u v q p) : v ∈ u::p :=
  h.2.2.1.choose_spec.1.last

theorem clip_lt {x : ℝ} : clipped c i k d e A B ω η < x ↔
    A < x ∨ ∃ u v p, d.Hit c i k ω u ∧ e.Hit c (i+1) k η v ∧
      Permitted {v | Sharp.band g c k v} u v p ∧ -B < x ∧
      c.cost (d.tag c i k u ω) (e.tag c (i+1) k v η) (walkPay c.Λ ω.1 u p) < x := by
  constructor
  · intro h
    obtain ⟨y,h₁,h₂⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) h
    rcases h₁ with rfl|⟨q,⟨u,v,p,h⟩,rfl⟩
    · exact Or.inl h₂
    rw [max_lt_iff] at h₂
    exact Or.inr ⟨u,v,p,h.1,h.2.1,⟨h.2.2.1.choose_spec.1.itinerary,h.2.2.2⟩,
      h₂.1,h.2.2.1.pay.trans_lt h₂.2⟩
  rintro (h|⟨u,v,p,hu,hv,⟨hp,hb⟩,h₁,h₂⟩)
  · exact (clip_le _ _ _ _ _ _ _ _ _).trans_lt h
  exact (Link.le ⟨hu,hv,⟨_,hp.realize _ _,rfl⟩,hb⟩ A B).trans_lt (max_lt h₁ h₂)

theorem measurable_clip {Ω : Type*} [MeasurableSpace Ω] {f f' : Ω → Inputs} (hf : Measurable f)
    (hf' : Measurable f') (c : Setup) (i k : ℤ) (d e : Wall g) (A B : ℝ) :
    Measurable (fun x => clipped c i k d e A B (f x) (f' x)) := by
  refine measurable_of_Iio fun r => measurableSet_setOfPred.mpr ?_
  change Measurable (fun x => clipped c i k d e A B (f x) (f' x) < r)
  simp_rw [clip_lt]
  apply measurable_const.or
  refine Measurable.exists fun u => Measurable.exists fun v => Measurable.exists fun p => ?_
  refine ((d.measurable_hit _ _ _ _).comp hf).and (((e.measurable_hit _ _ _ _).comp hf').and
    (measurable_const.and (measurable_const.and (Measurable.lt ?_ measurable_const))))
  have hw := (measurable_walkPay c.Λ u p).comp (measurable_fst.comp hf)
  have ht : Measurable (fun _ : Ω => Penalty.v c.Λ * duration c.Λ u v) := measurable_const
  exact ((((ht.sub hw).div_const c.β).sub
    ((e.measurable_tag c (i+1) k v).comp hf')).add ((d.measurable_tag c i k u).comp hf))

theorem Link.shift (hg : FrameAt g c)
    (h : Link c i k d e (Road.shift (place g c j t) ω) (Road.shift (place g c j t) η) u v q p) :
    Link c (i+j) (k+t) d e ω η (u.shift (place g c j t)) (v.shift (place g c j t)) q
      (p.map fun w => w.shift (place g c j t)) := by
  rw [Link,show i+j+1=i+1+j by omega,d.hit_shift,e.hit_shift,d.tag_shift,e.tag_shift]
  refine ⟨h.1,h.2.1,h.2.2.1.shift,?_⟩
  intro w hw
  rw [← List.map_cons (f := fun w : Vertex => w.shift (place g c j t))] at hw
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hw
  exact (band_place hg _ _ _ _).mpr (h.2.2.2 w hw')

theorem clip_shift_le (hg : FrameAt g c) (i k j t : ℤ) (d e : Wall g) (A B : ℝ) (ω η : Inputs) :
    clipped c (i+j) (k+t) d e A B ω η ≤
      clipped c i k d e A B (Road.shift (place g c j t) ω) (Road.shift (place g c j t) η) := by
  apply le_csInf (Set.insert_nonempty _ _)
  rintro x (rfl|⟨q,⟨u,v,p,h⟩,rfl⟩)
  · exact clip_le _ _ _ _ _ _ _ _ _
  exact (h.shift hg).le A B

theorem clip_shift (hg : FrameAt g c) (i k : ℤ) (d e : Wall g) (A B : ℝ) (ω η : Inputs) :
    clipped c i k d e A B ω η =
      clipped c 0 0 d e A B (Road.shift (place g c i k) ω) (Road.shift (place g c i k) η) := by
  refine le_antisymm (by simpa only [zero_add] using clip_shift_le hg 0 0 i k d e A B ω η) ?_
  simpa only [add_neg_cancel,Road.shift_shift,← place_add,neg_add_cancel,place_zero,
    Road.shift_zero] using clip_shift_le hg i k (-i) (-k) d e A B
      (Road.shift (place g c i k) ω) (Road.shift (place g c i k) η)

end
end KPZ.SelectedPaths.Arms
