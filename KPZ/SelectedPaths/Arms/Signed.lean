module

public import KPZ.SelectedPaths.Arms.Crossings

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}

def Signed (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (u v : Vertex) (q : ℝ) :=
  Along Λ z X u v q ∨ Along Λ z X v u (-q)

theorem Signed.reverse {z : Environment} {X : ℤ → ℤ} (h : Signed Λ z X u v q) :
    Signed Λ z X v u (-q) := h.symm.imp_right (by simp)

def Wall.middle (d : Wall g) (c : Setup) (i k : ℤ) (ω : Inputs) : Marked :=
  let v := d.center c i k ω
  ⟨v,localValue c.Λ c.r (c.label true) (d.foot c i k) v ω / c.β⟩

theorem Wall.Hit.arm (h : d.Hit c i k ω v) (hg : FrameAt g c)
    (hd : d.signed = true) (hb : Sharp.band g c k v) :
    ∃ q, Signed c.Λ ω.1 ((d.road c i k).site ω) (d.center c i k ω) v q ∧
      (d.tag c i k v ω).value = (d.middle c i k ω).value + q/c.β := by
  let u := d.center c i k ω
  let cost (x : Vertex) := localValue c.Λ c.r (c.label true) (d.foot c i k) x ω +
    d.charge c i k x.height ω
  have hu : d.Hit c i k ω u := rfl
  have hu' : InWindow c.f (d.foot c i k) 4 u :=
    d.window hg (by rw [show Lower.time c u = _ from d.center_time hg i k ω]; simp)
  have hv' := h.in_window hg hb
  refine ⟨cost v - cost u,?_,?_⟩
  · rcases le_total u.height v.height with ht|ht
    · exact Or.inl (bias_along c.layers c.Λ c.r hu h ht hu' hv')
    right
    rw [neg_sub]
    exact bias_along c.layers c.Λ c.r h hu ht hv' hu'
  simp only [Wall.tag,hd,ite_true,Wall.middle,cost,u]
  rw [show (d.center c i k ω).height = 2*(place g c i k).1 from rfl]
  ring

theorem Link.signed (h : Link c i k d e ω η u v q p) (hg : FrameAt g c)
    (hd : d.signed = true) (he : e.signed = true) (hω : η.1 = ω.1) :
    ∃ a b r : ℝ, Signed c.Λ ω.1 ((d.road c i k).site ω) (d.center c i k ω) u a ∧
      Signed c.Λ ω.1 ((e.road c (i+1) k).site η) v (e.center c (i+1) k η) b ∧
      Walk c.Λ ω.1 u v r p ∧
      q = c.corrected (d.middle c i k ω) (e.middle c (i+1) k η) (a+charge c.Λ u v r+b) := by
  obtain ⟨a,ha,ha'⟩ := h.1.arm hg hd (h.2.2.2 _ List.mem_cons_self)
  obtain ⟨b,hb,hb'⟩ := h.2.1.arm hg he (h.2.2.2 _ h.last)
  obtain ⟨r,hr,rfl⟩ := h.2.2.1
  rw [hω] at hb
  refine ⟨a,-b,r,ha,hb.reverse,hr,?_⟩
  rw [Setup.cost,Setup.corrected,Setup.corrected,ha',hb']
  change charge c.Λ u v r / _ - _ + _ = _
  ring

theorem hits_finite (hg : FrameAt g c) (i k : ℤ) (d : Wall g) (ω : Inputs) :
    {v | d.Hit c i k ω v ∧ Sharp.band g c k v}.Finite := by
  apply Set.Finite.of_injOn (f := Vertex.height) _ _ (Set.finite_Icc
    (2*(d.foot c i k).1-4*(2*c.f.layers):ℤ) (2*(d.foot c i k).1+4*(2*c.f.layers)))
  · rintro v ⟨hv,hb⟩
    have hw := hv.in_window hg hb
    rw [InWindow,abs_le] at hw
    rw [Set.mem_Icc]
    omega
  rintro u ⟨hu,_⟩ v ⟨hv,_⟩ ht
  exact Through.unique hu hv ht

theorem quotes_finite (hg : FrameAt g c) (i k : ℤ) (d e : Wall g) (ω η : Inputs) :
    (quotes c i k d e ω η).Finite := by
  let costs (u v : Vertex) := (fun r => c.cost (d.tag c i k u ω) (e.tag c (i+1) k v η) r) ''
    {r | ∃ p, Walk c.Λ ω.1 u v r p}
  have hf (u v) : (costs u v).Finite := (Walk.finite_rewards _ _ _ _).image _
  apply ((hits_finite hg i k d ω).biUnion (fun u _ =>
    (hits_finite hg (i+1) k e η).biUnion (fun v _ => hf u v))).subset
  rintro q ⟨u,v,p,h⟩
  refine Set.mem_iUnion₂.mpr ⟨u,⟨h.1,h.2.2.2 _ List.mem_cons_self⟩,Set.mem_iUnion₂.mpr
    ⟨v,⟨h.2.1,h.2.2.2 _ h.last⟩,?_⟩⟩
  obtain ⟨r,hr,rfl⟩ := h.2.2.1
  exact ⟨r,⟨p,hr⟩,rfl⟩

theorem clip_eq (hg : FrameAt g c) (hl : (quotes c i k d e ω η).Nonempty)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    clipped c i k d e A B ω η = max (-B) (min (minimum c i k d e ω η) A) := by
  have he := quotes_finite hg i k d e ω η
  rw [max_min_distrib_left, max_eq_right ((neg_nonpos.mpr hb).trans ha)]
  apply le_antisymm
  · exact le_min (csInf_le (clip_bounded _ _ _ _ _ _ _ _ _)
      (.inr ⟨_,hl.csInf_mem he,rfl⟩)) (clip_le _ _ _ _ _ _ _ _ _)
  apply le_csInf (Set.insert_nonempty _ _)
  rintro x (rfl|⟨q,hq,rfl⟩)
  · exact min_le_right _ _
  exact (min_le_left _ _).trans (max_le_max le_rfl (csInf_le he.bddBelow hq))

end
end KPZ.SelectedPaths.Arms
