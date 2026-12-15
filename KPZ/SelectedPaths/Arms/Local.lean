module

public import KPZ.SelectedPaths.Arms.Pair

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}
  {a b : End g}

theorem Wall.transfer (hg : FrameAt g c) (h : d.Hit c i 0 ω v) (hb : Sharp.band g c 0 v)
    (hi : 0 ≤ i) (hi' : i ≤ 1) (he : ∀ x ∈ Local.box c.f 0 200, Agree ω η x) :
    d.Hit c i 0 η v ∧ d.tag c i 0 v ω = d.tag c i 0 v η := by
  let l := c.label true
  let p := d.foot c i 0
  have hu : InWindow c.f p 4 v := h.in_window hg hb
  have hp : p ∈ Local.box c.f 0 4 := place_small hg i hi hi' d.phase
  have hr : ∀ x ∈ region l p 4, Agree ω η x :=
    fun x hx => he x (box_mono c.drift.le (by decide : 4+(4+107) ≤ 200)
      (box_add hp (region_subset_box l c.drift.le _ _ hx)))
  have hl := visits_uses c.scale l (l.anchor p (index c.f p v)) v ω η fun x hx =>
    hr x (box_subset_region _ _ (index_mem c.layers hu)
      (box_mono c.drift.le (by decide : 30 ≤ 107) hx))
  have hv := Label.visit_index (l := l) (a := p) c.layers h
  change l.Visits _ ω v = l.Visits _ η v at hl
  rw [hl] at hv
  refine ⟨((l.visit_iff _ _ _ _).mp hv).1,?_⟩
  have hv' := localValue_window c.scale c.Λ c.r l hu ω η hr
  have hq (t : ℤ) : d.charge c i 0 t ω = d.charge c i 0 t η :=
    bias_uses c.scale _ _ _ _ _ _ ω η hr
  change localValue c.Λ c.r (c.label true) (d.foot c i 0) v ω =
    localValue c.Λ c.r (c.label true) (d.foot c i 0) v η at hv'
  simp only [tag,hq,hv']

theorem Link.near (hg : FrameAt g c) (h : Link c 0 0 d e ω η u v q p) (hw : w ∈ u::p) :
    Lattice.distance 0 (c.tile w) ≤ 8 := by
  have hl : time c u ≤ time c w := time_mono c (w := w) (h.2.2.1.between hw).1
  have hr : time c w ≤ time c v := time_mono c (v := w) (h.2.2.1.between hw).2
  have ha := h.1.time hg (h.2.2.2 _ List.mem_cons_self)
  have hb := h.2.1.time hg (h.2.2.2 _ h.last)
  have hc := h.2.2.2 _ hw
  simp only [levelTime,Sharp.band,zero_add,Int.cast_zero,Int.cast_one,zero_mul,mul_zero,
    mul_one,add_zero,sub_zero,abs_le] at ha hb hc
  have ht : |time c w| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [ha,hb,hl,hr,g.s_le,g.s_pos]
  have hs : |along c w| ≤ 3 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ g.remaining <;>
      rw [along_eq] <;> linarith only [abs_le.mp ht,hc,g.s_le]
  rw [distance_bounds,Setup.tile]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,Nat.cast_ofNat]
  unfold along at hs
  constructor <;> rw [← Int.cast_le (R := ℝ),Int.cast_abs,abs_le] <;> push_cast <;> constructor <;>
    linarith only [ha,hb,hl,hr,abs_le.mp hs,space_bounds c w,time_bounds c w,g.s_le,g.s_pos]

theorem Link.transfer {ω' η' : Inputs} (hg : FrameAt g c) (h : Link c 0 0 d e ω η u v q p)
    (he : ∀ x ∈ Local.box c.f 0 200, Agree ω ω' x)
    (he' : ∀ x ∈ Local.box c.f 0 200, Agree η η' x) :
    Link c 0 0 d e ω' η' u v q p := by
  obtain ⟨ha,ha'⟩ := Wall.transfer hg h.1 (h.2.2.2 _ List.mem_cons_self) le_rfl zero_le_one he
  obtain ⟨hb,hb'⟩ := Wall.transfer hg h.2.1 (h.2.2.2 _ h.last) (by decide) (by decide) he'
  refine ⟨ha,hb,?_,h.2.2.2⟩
  rw [← ha',← hb']
  refine h.2.2.1.transfer fun w hw => he _ ?_
  have hu := box_add (c.base_near.mpr (h.near hg hw)) (c.cell_tile w)
  rw [c.base_zero] at hu
  exact box_mono c.drift.le (by decide) hu

theorem toll_uses (hg : FrameAt g c) (i k : ℤ) (a b : End g) (A B : ℝ) :
    Uses (neighborhood g c i k) (toll c i k a b A B) := by
  have aux (ω η : Inputs) (he : ∀ x ∈ Local.box c.f 0 200, Agree ω η x) :
      toll c 0 0 a b A B η ≤ toll c 0 0 a b A B ω := by
    apply le_csInf (Set.insert_nonempty _ _)
    rintro q (rfl|⟨q,⟨u,v,p,h⟩,rfl⟩)
    · exact toll_le _ _ _ _ _ _ _ _
    exact (h.transfer hg (fun x hx => a.agree (he x hx)) (fun x hx => b.agree (he x hx))).le _ _
  intro ω η he
  rw [toll_shift hg i k a b A B ω,toll_shift hg i k a b A B η]
  have hu : ∀ x ∈ Local.box c.f 0 200, Agree (Road.shift (place g c i k) ω)
      (Road.shift (place g c i k) η) x := fun _ hx => he _ (place_near hg i k hx)
  exact le_antisymm (aux _ _ (fun x hx => ⟨(hu x hx).1.symm,(hu x hx).2.symm⟩)) (aux _ _ hu)

end
end KPZ.SelectedPaths.Arms
