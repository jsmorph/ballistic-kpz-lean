module

public import KPZ.Sharp.Coordinates
public import KPZ.Realize.Theorem

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

def Positive (c : Setup) (ω : Inputs) :=
  ∀ a b r w, Walk c.Λ ω.1 a b r w → 0 ≤ defect c.Λ a b r ω.1

theorem positive_ae (c : Setup) : ∀ᵐ ω ∂inputs c.Λ, Positive c ω :=
  (Road.bits_law c.Λ).quasiMeasurePreserving.ae (defect_nonnegative c.valid)

def Trip (c : Setup) (ω : Inputs) (S : Set Vertex) (x y : Vertex) (d : ℝ) :=
  ∃ r w, Walk c.Λ ω.1 x y r w ∧ (∀ v ∈ x::w, v ∈ S) ∧ defect c.Λ x y r ω.1 ≤ d

variable {S S' : Set Vertex} {a b e f : Vertex} {r d d' : ℝ}
  {w : List Vertex} {i j x y x' y' : ℤ}

private theorem site_at (h : Walk c.Λ ω.1 a b r w) (ha : a.height ≤ 2*i)
    (hb : 2*i ≤ b.height) : ∃ x, Vertex.site i x ∈ a::w := by
  induction h with
  | nil a =>
    cases a with
    | site t x =>
      simp only [Vertex.height] at ha hb
      exact ⟨x,by simp [show i = t by omega]⟩
    | mid => simp only [Vertex.height] at ha hb; omega
  | @cons a b e r s p h _ ih =>
    rcases ha.eq_or_lt with he|he
    · cases a with
      | site t x =>
        simp only [Vertex.height] at he
        exact ⟨x,by simp [show i = t by omega]⟩
      | mid => simp only [Vertex.height] at he; omega
    have hl : b.height ≤ 2*i := by
      cases h <;> simp only [Vertex.height] at * <;> omega
    obtain ⟨z,hz⟩ := ih hl hb
    exact ⟨z,List.mem_cons_of_mem _ hz⟩

namespace Trip

theorem mono (h : Trip c ω S a b d) (hs : S ⊆ S') (hd : d ≤ d') : Trip c ω S' a b d' := by
  obtain ⟨r,w,hw,hv,he⟩ := h
  exact ⟨r,w,hw,fun _ h' => hs (hv _ h'),he.trans hd⟩

theorem ends (h : Trip c ω S a b d) : a ∈ S ∧ b ∈ S ∧ a.height ≤ b.height ∧
    |b.position-a.position| ≤ b.height-a.height := by
  obtain ⟨r,w,hw,hv,_⟩ := h
  exact ⟨hv _ List.mem_cons_self,hv _ hw.last,hw.time,hw.displacement⟩

theorem nonneg (h : Trip c ω S a b d) (hp : Positive c ω) : 0 ≤ d := by
  obtain ⟨r,w,hw,_,he⟩ := h
  exact (hp _ _ _ _ hw).trans he

theorem append (h : Trip c ω S a b d) (h' : Trip c ω S b e d') :
    Trip c ω S a e (d+d') := by
  obtain ⟨r,w,hw,hv,he⟩ := h
  obtain ⟨t,w',hw',hv',he'⟩ := h'
  refine ⟨_,_,hw.append hw',?_,?_⟩
  · intro v h
    rw [← List.cons_append] at h
    rcases List.mem_append.mp h with h|h
    · exact hv _ h
    exact hv' _ (List.mem_cons_of_mem _ h)
  rw [defect_append _ _ b]
  exact add_le_add he he'

theorem split (h : Walk c.Λ ω.1 a b r w) (hs : ∀ v ∈ a::w, v ∈ S) (he : e ∈ a::w) :
    ∃ d d' : ℝ, Trip c ω S a e d ∧ Trip c ω S e b d' ∧ d+d' = defect c.Λ a b r ω.1 := by
  obtain ⟨p,q,t,u,rfl,rfl,hp,hq⟩ := h.split he
  refine ⟨_,_,⟨_,_,hp,?_,le_rfl⟩,⟨_,_,hq,?_,le_rfl⟩,(defect_append _ _ _ _ _ _ _).symm⟩
  · intro v hv
    apply hs
    rw [← List.cons_append]
    exact List.mem_append_left _ hv
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact hs _ he
  exact hs _ (List.mem_cons_of_mem _ (List.mem_append_right _ hv))

theorem part (h : Walk c.Λ ω.1 a b r w) (hs : ∀ v ∈ a::w, v ∈ S)
    (hp : Positive c ω) (he : e ∈ a::w) (hf : f ∈ a::w) (ht : e.height < f.height) :
    Trip c ω S e f (defect c.Λ a b r ω.1) := by
  obtain ⟨p,q,t,u,rfl,rfl,h₁,h₂⟩ := h.split he
  have hf' : f ∈ e::q := by
    rw [← List.cons_append] at hf
    rcases List.mem_append.mp hf with h|h
    · obtain ⟨_,_,_,_,_,_,_,hf⟩ := h₁.split h
      exact (ht.not_ge hf.time).elim
    exact List.mem_cons_of_mem _ h
  have hs' (v) (hv : v ∈ e::q) : v ∈ S := by
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hs _ he
    exact hs _ (List.mem_cons_of_mem _ (List.mem_append_right _ hv))
  obtain ⟨d,d',hd,hd',hd₀⟩ := split h₂ hs' hf'
  apply hd.mono (Set.Subset.refl _)
  rw [defect_append _ _ e]
  linarith only [hd₀,hd'.nonneg hp,hp _ _ _ _ h₁]

theorem cut (h : Trip c ω S a b d) (ha : a.height ≤ 2*i) (hb : 2*i ≤ b.height) :
    ∃ x d₁ d₂, Trip c ω S a (.site i x) d₁ ∧ Trip c ω S (.site i x) b d₂ ∧ d₁+d₂ ≤ d := by
  obtain ⟨r,w,hw,hv,he⟩ := h
  obtain ⟨z,hz⟩ := site_at hw ha hb
  obtain ⟨s,t,hs,ht,hh⟩ := split hw hv hz
  exact ⟨z,s,t,hs,ht,hh.le.trans he⟩

theorem panel (h : Trip c ω S a b d) (ha : a.height ≤ 2*i) (hi : i ≤ j)
    (hb : 2*j ≤ b.height) :
    ∃ x y d₁ d₂ d₃, Trip c ω S a (.site i x) d₁ ∧
      Trip c ω S (.site i x) (.site j y) d₂ ∧ Trip c ω S (.site j y) b d₃ ∧ d₁+d₂+d₃ ≤ d := by
  obtain ⟨x,d₁,d',hl,hr,hd⟩ := h.cut ha (show 2*i ≤ b.height by omega)
  obtain ⟨y,d₂,d₃,hm,hb',hd'⟩ := hr.cut (show (Vertex.site i x).height ≤ 2*j by
    simp only [Vertex.height]; omega) hb
  exact ⟨x,y,_,_,_,hl,hm,hb',by linarith only [hd,hd']⟩

theorem cross (hp : Positive c ω) (h : Trip c ω S (.site i x) (.site j y) d)
    (h' : Trip c ω S (.site i x') (.site j y') d') (hx : x ≤ x') (hy : y' ≤ y) :
    Trip c ω S (.site i x') (.site j y) (d+d') ∧
    Trip c ω S (.site i x) (.site j y') (d+d') := by
  obtain ⟨r,w,hw,hv,he⟩ := h
  obtain ⟨t,w',hw',hv',he'⟩ := h'
  have hi := hw.time
  simp only [Vertex.height] at hi
  have hj : j = i+(↑(j-i).toNat:ℤ) := by omega
  have hh : ∃ v, v ∈ Vertex.site i x::w ∧ v ∈ Vertex.site i x'::w' := by
    rw [hj] at hw hw'
    exact hw.intersect hw' hx hy
  obtain ⟨v,h₁,h₂⟩ := hh
  obtain ⟨d₁,d₂,hl,hr,hd⟩ := split hw hv h₁
  obtain ⟨d₃,d₄,hl',hr',hd'⟩ := split hw' hv' h₂
  exact ⟨(hl'.append hr).mono (Set.Subset.refl _) (by
    linarith only [hd,hd',he,he',hl.nonneg hp,hr'.nonneg hp]),
    (hl.append hr').mono (Set.Subset.refl _) (by
    linarith only [hd,hd',he,he',hr.nonneg hp,hl'.nonneg hp])⟩

end Trip

end
end KPZ.SelectedPaths
