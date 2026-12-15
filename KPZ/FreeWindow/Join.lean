module

public import KPZ.FreeWindow.Fixed

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

theorem combine (hw : Regular w) (had : a ≤ d) (hde : d ≤ e)
    {l' : List Move} (hp : Segment (read w a d) i l)
    (hq : Segment (read w d e) (endpoint i l) l') :
    Segment (read w a e) i (l ++ l') := by
  filter_upwards [hp,hq] with B h₁ h₂
  rw [read_append hw had hde]
  exact h₁.append h₂

def Follows (w : ℝ → Slice) (b c R a d : ℝ) (i : ℤ) (l : List Move) :=
  ∃ P, Trajectory w a d i P ∧ OnStrip b c 0 R a d (site i P) ∧ P d = l

theorem follows_iff (hw : Regular w) (had : a ≤ d) :
    Follows w b c R a d i l ↔ Segment (read w a d) i l ∧
      ∀ u ∈ Icc a d, ∃ x y, l = x ++ y ∧
        Segment (read w a u) i x ∧ |(endpoint i x:ℝ)-(c+b*u)| ≤ R := by
  constructor
  · rintro ⟨P,hp,hx,rfl⟩
    refine ⟨hp.segment had le_rfl,?_⟩
    rintro u ⟨ha,hd⟩
    obtain ⟨y,hy⟩ := hp.initial ha hd
    have hu := hx u ⟨ha,hd⟩
    rw [sub_zero] at hu
    exact ⟨_,y,hy,hp.segment ha hd,hu⟩
  rintro ⟨hl,h⟩
  obtain ⟨P,hP,rfl⟩ := realize hw had hl
  refine ⟨P,hP,?_,rfl⟩
  rintro u ⟨ha,hd⟩
  obtain ⟨x,y,he,hp,hx⟩ := h u ⟨ha,hd⟩
  obtain ⟨z,hz⟩ := hP.initial ha hd
  rw [sub_zero,site,← segment_prefix_unique hp (hP.segment ha hd) (he.symm.trans hz)]
  exact hx

theorem Follows.append (hw : Regular w) (had : a ≤ d) (hde : d ≤ e)
    {l' : List Move} (hp : Follows w b c R a d i l)
    (hq : Follows w b c R d e (endpoint i l) l') :
    Follows w b c R a e i (l ++ l') := by
  obtain ⟨hp,h⟩ := (follows_iff hw had).mp hp
  obtain ⟨hq,g⟩ := (follows_iff hw hde).mp hq
  refine (follows_iff hw (had.trans hde)).mpr ⟨combine hw had hde hp hq,?_⟩
  rintro u ⟨ha,he⟩
  rcases le_total u d with hd|hd
  · obtain ⟨x,y,h₁,h₂,h₃⟩ := h u ⟨ha,hd⟩
    exact ⟨x,y++l',by rw [← List.append_assoc,← h₁],h₂,h₃⟩
  obtain ⟨x,y,h₁,h₂,h₃⟩ := g u ⟨hd,he⟩
  exact ⟨l++x,y,by rw [h₁,List.append_assoc],combine hw had hd hp h₂,
    by rw [endpoint_append];exact h₃⟩

theorem Follows.trim (hw : Regular w) (hau : a ≤ u) (hud : u ≤ d)
    (hp : Follows w b c R a d i l) (he : w u {i} = w a {i}) :
    Follows w b c R u d i l := by
  obtain ⟨P,hp,hx,rfl⟩ := hp
  refine ⟨P,⟨?_,fun v f hv hvf hf => hp.portion v f (hau.trans hv) hvf hf⟩,
    fun t ht => hx t ⟨hau.trans ht.1,ht.2⟩,rfl⟩
  rw [hp.constant hw le_rfl hau hud (by rw [site,hp.start];exact he),hp.start]

theorem Follows.extend (hw : Regular w) (had : a ≤ d) (hde : d ≤ e)
    (hp : Follows w b c R a d i l) (he : w e {endpoint i l} = w d {endpoint i l})
    (hx : ∀ u ∈ Icc d e, |(endpoint i l:ℝ)-(c+b*u)| ≤ R) :
    Follows w b c R a e i l := by
  let j := endpoint i l
  have hc := BoxBounds.consistent hw hde
  have h₀ : read w d e {j} = [] := by simp [BoxBounds.read,j,he]
  have h₁ : Path (read w d e {j}) j [] := by rw [h₀];exact .nil _
  have hs : Segment (read w d e) j [] :=
    (word_inside h₁ (fun _ hh => Barrier.in_view hc hh) (Finset.mem_singleton_self _)).segment hc h₁
  obtain ⟨P,hP,hend⟩ := realize hw hde hs
  have hq : Follows w b c R d e j [] := by
    refine ⟨P,hP,?_,hend⟩
    rintro u ⟨hu,hv⟩
    obtain ⟨x,hh⟩ := hP.initial hu hv
    rw [hend,eq_comm,List.append_eq_nil_iff] at hh
    rw [site,hh.1,sub_zero]
    exact hx u ⟨hu,hv⟩
  simpa using hp.append hw had hde hq

end
end KPZ.FreeWindow
