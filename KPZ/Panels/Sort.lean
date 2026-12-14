module

public import KPZ.Panels.Basic

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Vertex

variable {Λ : ℕ} {z : Environment} {a b d e : Vertex} {p q : List Vertex} {r s : ℝ}

theorem before_bounds (v : Vertex) :
    2*before v ≤ v.height ∧ v.height ≤ 2*before v+1 := by
  cases v <;> simp only [before,Vertex.height] <;> omega

theorem before_le (h : a.height ≤ b.height) : before a ≤ before b := by
  have := before_bounds a
  have := before_bounds b
  omega

theorem pos_eq (h : before a = before d) (k : a.position = d.position) : a = d := by
  cases a <;> cases d <;> simp only [before,Vertex.position,site.injEq,mid.injEq] at * <;> omega

private theorem arc_shift (edge : Arc Λ z a d r) : |d.position-a.position| ≤ 1 := by
  cases edge <;> simp only [Vertex.position,abs_le] <;> omega

theorem walk_visit (w : Walk Λ z a b r p) (k : ℤ)
    (h : a.position ≤ k ∧ k ≤ b.position ∨ b.position ≤ k ∧ k ≤ a.position) :
    ∃ v ∈ a::p, v.position = k := by
  induction w with
  | nil a => exact ⟨a,by simp,by omega⟩
  | @cons a d b r s p edge w ih =>
    by_cases ha : a.position = k
    · exact ⟨a,by simp,ha⟩
    have hd := arc_shift edge
    obtain ⟨v,hv,hk⟩ := ih (by rw [abs_le] at hd; omega)
    exact ⟨v,List.mem_cons_of_mem _ hv,hk⟩

theorem walk_between (w : Walk Λ z a b r p) (v : Vertex) (h : v ∈ a::p) :
    a.height ≤ v.height ∧ v.height ≤ b.height := by
  obtain ⟨_,_,_,_,_,_,x,y⟩ := w.split h
  exact ⟨x.time,y.time⟩

private theorem visit_middle (w : Walk Λ z a b r p) (k : ℤ)
    (hb : b.height ≤ 2*before a+2)
    (h : a.position ≤ 2*k+1 ∧ 2*k+1 ≤ b.position ∨ b.position ≤ 2*k+1 ∧ 2*k+1 ≤ a.position) :
    mid (before a) k ∈ a::p := by
  obtain ⟨v,hv,hk⟩ := walk_visit w _ h
  have h' := walk_between w _ hv
  have := before_bounds a
  have he : v = mid (before a) k := by
    cases v with
    | site j x =>
      change 2*x = 2*k+1 at hk
      omega
    | mid j x =>
      change 2*x+1 = 2*k+1 at hk
      change a.height ≤ 2*j+1 ∧ 2*j+1 ≤ b.height at h'
      exact congrArg₂ mid (by omega) (by omega)
  rwa [← he]

private theorem meet (w : Walk Λ z a b r p) (w' : Walk Λ z d e s q)
    (h₀ : before a = before d) (h₁ : before b = before e)
    (hb : b.height ≤ 2*before a+2) (he : e.height ≤ 2*before d+2)
    (ha : a.position ≤ d.position) (hd : e.position ≤ b.position) :
    ∃ u, u ∈ a::p ∧ u ∈ d::q := by
  rcases ha.eq_or_lt with h|ha
  · exact ⟨a,by simp,by simp [pos_eq h₀ h]⟩
  rcases hd.eq_or_lt with h|hd
  · exact ⟨b,w.last,by rw [pos_eq h₁ h.symm]; exact w'.last⟩
  have hx := w.displacement
  have hy := w'.displacement
  rw [abs_le] at hx hy
  have := before_bounds a
  have := before_bounds d
  have par (v : Vertex) : v.height = 2*before v+v.position-2*(v.position/2) := by
    cases v <;> simp only [Vertex.height,Vertex.position,before] <;> omega
  have := par a
  have := par d
  refine ⟨mid (before a) (a.position/2),visit_middle w _ hb ?_,?_⟩
  · left
    omega
  · rw [h₀]
    apply visit_middle w' _ he
    right
    omega

def left (a d : Vertex) : Vertex := if a.position ≤ d.position then a else d
def right (a d : Vertex) : Vertex := if a.position ≤ d.position then d else a

theorem left_le (a d : Vertex) : (left a d).position ≤ d.position := by
  unfold left
  split <;> omega

theorem right_le (a d : Vertex) : d.position ≤ (right a d).position := by
  unfold right
  split <;> omega

theorem before_left (h : before a = before d) : before (left a d) = before a := by
  unfold left
  split <;> omega

theorem before_right (h : before a = before d) : before (right a d) = before a := by
  unfold right
  split <;> omega

section
variable {B : Vertex → Prop}

private theorem exchange (w : Walk Λ z a b r p) (w' : Walk Λ z d e s q)
    (hp : ∀ v ∈ a::p, B v) (hq : ∀ v ∈ d::q, B v)
    (h : ∃ u, u ∈ a::p ∧ u ∈ d::q) :
    ∃ x y t u, r+s = t+u ∧ Walk Λ z a e t x ∧ Walk Λ z d b u y ∧
      (∀ v ∈ a::x, B v) ∧ (∀ v ∈ d::y, B v) := by
  obtain ⟨_,hx,hy⟩ := h
  obtain ⟨p₁,p₂,_,_,rfl,rfl,w₁,w₂⟩ := w.split hx
  obtain ⟨q₁,q₂,_,_,rfl,rfl,w₃,w₄⟩ := w'.split hy
  refine ⟨_,_,_,_,by ring,w₁.append w₄,w₃.append w₂,?_⟩
  simp only [List.forall_mem_cons,List.forall_mem_append] at hp hq ⊢
  exact ⟨⟨hp.1,hp.2.1,hq.2.2⟩,hq.1,hq.2.1,hp.2.2⟩

private theorem sort_short (w : Walk Λ z a b r p) (w' : Walk Λ z d e s q)
    (hp : ∀ v ∈ a::p, B v) (hq : ∀ v ∈ d::q, B v)
    (h₀ : before a = before d) (h₁ : before b = before e)
    (hb : b.height ≤ 2*before a+2) (he : e.height ≤ 2*before d+2) :
    ∃ x y t u, r+s = t+u ∧ Walk Λ z (left a d) (left b e) t x ∧
      Walk Λ z (right a d) (right b e) u y ∧
      (∀ v ∈ left a d::x, B v) ∧ (∀ v ∈ right a d::y, B v) := by
  unfold left right
  split <;> rename_i ha
  · split <;> rename_i hd
    · exact ⟨_,_,_,_,rfl,w,w',hp,hq⟩
    · exact exchange w w' hp hq (meet w w' h₀ h₁ hb he ha (le_of_not_ge hd))
  · rw [add_comm r s]
    split <;> rename_i hd
    · exact exchange w' w hq hp (meet w' w h₀.symm h₁.symm he hb (le_of_not_ge ha) hd)
    · exact ⟨_,_,_,_,rfl,w',w,hq,hp⟩

end

theorem split_site (w : Walk Λ z a b r p) (h : before a < before b) :
    ∃ (v : Vertex) (p₁ p₂ : List Vertex) (s t : ℝ), p = p₁++p₂ ∧ r = s+t ∧
      Walk Λ z a v s p₁ ∧ Walk Λ z v b t p₂ ∧ v.height = 2*before a+2 ∧
      before v = before a+1 := by
  have hv : ∃ v ∈ a::p, v.height = 2*before a+2 := by
    cases w with
    | nil => omega
    | cons edge t =>
      cases edge with
      | stay j x => exact ⟨.site (j+1) x,by simp,by simp [before,Vertex.height]; omega⟩
      | leave j k y _ => exact ⟨.site (j+1) y,by simp,by simp [before,Vertex.height]; omega⟩
      | enter j x k _ =>
        cases t with
        | nil => simp [before] at h
        | cons edge' _ =>
          cases edge' with
          | leave _ _ y _ => exact ⟨.site (j+1) y,by simp,by simp [before,Vertex.height]; omega⟩
  obtain ⟨v,hv,he⟩ := hv
  obtain ⟨_,_,_,_,h₁,h₂,w₁,w₂⟩ := w.split hv
  have := before_bounds v
  exact ⟨_,_,_,_,_,h₁,h₂,w₁,w₂,he,by omega⟩

variable {B D L R : Vertex → Prop}

private theorem at_site (w : Walk Λ z a b r p) (h : before a < before b)
    (hB : ∀ v ∈ a::p, B v) :
    ∃ (v : Vertex) (p₁ p₂ : List Vertex) (s t : ℝ), r = s+t ∧
      Walk Λ z a v s p₁ ∧ Walk Λ z v b t p₂ ∧ v.height = 2*before a+2 ∧
      before v = before a+1 ∧ (∀ x ∈ a::p₁, B x) ∧ (∀ x ∈ v::p₂, B x) := by
  obtain ⟨v,x,y,t,u,rfl,hr,w₁,w₂,hh,hb⟩ := split_site w h
  refine ⟨_,_,_,_,_,hr,w₁,w₂,hh,hb,?_⟩
  simp only [List.forall_mem_cons,List.forall_mem_append] at hB ⊢
  exact ⟨⟨hB.1,hB.2.1⟩,List.forall_mem_cons.mpr ⟨hB.1,hB.2.1⟩ v w₁.last,hB.2.2⟩

private theorem close (w : Walk Λ z a b r p) (hb : b.height ≤ 2*before a+2)
    (v : Vertex) (hv : v ∈ a::p) : |v.position-a.position| ≤ 2 := by
  obtain ⟨_,_,_,_,_,_,x,y⟩ := w.split hv
  have := before_bounds a
  have := y.time
  exact x.displacement.trans (by omega)

private theorem sort_chunk
    (hL : ∀ x y : Vertex, B x → D y → x.position ≤ y.position+2 → L x)
    (hR : ∀ x y : Vertex, B x → D y → y.position ≤ x.position+2 → R x)
    (w : Walk Λ z a b r p) (w' : Walk Λ z d e s q)
    (hp : ∀ v ∈ a::p, B v) (hq : ∀ v ∈ d::q, B v)
    (hd : D d)
    (h₀ : before a = before d) (h₁ : before b = before e)
    (hb : b.height ≤ 2*before a+2) (he : e.height ≤ 2*before d+2) :
    ∃ x y t u, r+s = t+u ∧ Walk Λ z (left a d) (left b e) t x ∧
      Walk Λ z (right a d) (right b e) u y ∧
      (∀ v ∈ left a d::x, L v) ∧ (∀ v ∈ right a d::y, R v) := by
  obtain ⟨x,y,t,u,hr,wl,wr,bl,br⟩ := sort_short w w' hp hq h₀ h₁ hb he
  refine ⟨_,_,_,_,hr,wl,wr,fun v hv => hL _ d (bl _ hv) hd ?_,
    fun v hv => hR _ d (br _ hv) hd ?_⟩
  · have := abs_le.mp <| close wl (by rw [before_left h₀]; unfold left; split <;> omega) _ hv
    have := left_le a d
    omega
  · have := abs_le.mp <| close wr (by rw [before_right h₀]; unfold right; split <;> omega) _ hv
    have := right_le a d
    omega

theorem sort_walks
    (hL : ∀ x y : Vertex, B x → D y → x.position ≤ y.position+2 → L x)
    (hR : ∀ x y : Vertex, B x → D y → y.position ≤ x.position+2 → R x)
    (w : Walk Λ z a b r p) (w' : Walk Λ z d e s q)
    (hp : ∀ v ∈ a::p, B v) (hq : ∀ v ∈ d::q, B v)
    (hd : ∀ v ∈ d::q, D v)
    (h₀ : before a = before d) (h₁ : before b = before e) :
    ∃ x y t u, r+s = t+u ∧ Walk Λ z (left a d) (left b e) t x ∧
      Walk Λ z (right a d) (right b e) u y ∧
      (∀ v ∈ left a d::x, L v) ∧ (∀ v ∈ right a d::y, R v) := by
  have hb := before_le w.time
  obtain ⟨n,hn⟩ : ∃ n : ℕ, before b = before a+n := ⟨(before b-before a).toNat,by omega⟩
  clear hb
  induction n generalizing a d r s p q with
  | zero =>
    have := before_bounds b
    have := before_bounds e
    exact sort_chunk hL hR w w' hp hq (hd _ List.mem_cons_self) h₀ h₁ (by omega) (by omega)
  | succ n ih =>
    obtain ⟨a',_,_,_,_,rfl,w₁,w₂,hₐ,hₐ',hp₁,hp₂⟩ := at_site w (by omega) hp
    obtain ⟨d',_,_,_,_,rfl,w₃,w₄,hh,hh',hq₁,hq₂⟩ :=
      at_site (B := fun v => B v ∧ D v) w' (by omega) (fun v hv => ⟨hq v hv,hd v hv⟩)
    have h₂ : before a' = before d' := by omega
    obtain ⟨_,_,_,_,hr,wl,wr,bl,br⟩ :=
      sort_chunk hL hR w₁ w₃ hp₁ (fun v hv => (hq₁ v hv).1) (hd _ List.mem_cons_self)
        h₀ h₂ hₐ.le hh.le
    obtain ⟨_,_,_,_,hr',wl',wr',bl',br'⟩ :=
      ih w₂ w₄ hp₂ (fun v hv => (hq₂ v hv).1) (fun v hv => (hq₂ v hv).2) h₂ (by omega)
    refine ⟨_,_,_,_,by linarith,wl.append wl',wr.append wr',?_⟩
    simp only [List.forall_mem_cons,List.forall_mem_append] at bl bl' br br' ⊢
    exact ⟨⟨bl.1,bl.2,bl'.2⟩,br.1,br.2,br'.2⟩

end
end KPZ.Panels
