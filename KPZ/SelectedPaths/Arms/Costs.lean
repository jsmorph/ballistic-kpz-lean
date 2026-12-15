module

public import KPZ.SelectedPaths.Arms.Relative

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

variable {Λ : ℕ} {z : Environment} {X : ℤ → ℤ} {u v w : Vertex} {p l : List Vertex}
  {q r s : ℝ} {g : Grid} {c : Setup}

private theorem arc_unique (ha : Arc Λ z u v q) (hb : Arc Λ z u w r)
    (hu : Through X u) (hv : Through X v) (hw : Through X w) : v = w := by
  cases ha <;> cases hb <;> simp only [Through] at hu hv hw <;> grind

private theorem walk_unique (ha : Walk Λ z u v q p) (hb : Walk Λ z u v r l)
    (hu : ∀ a ∈ u::p, Through X a) (hv : ∀ a ∈ u::l, Through X a) : q = r := by
  induction ha generalizing r l with
  | nil =>
    cases hb with
    | nil => rfl
    | cons e h => exact (e.increasing.not_ge h.time).elim
  | cons e h ih =>
    cases hb with
    | nil => exact (e.increasing.not_ge h.time).elim
    | cons e' h' =>
      obtain ⟨h₀,h₁⟩ := List.forall_mem_cons.mp hu
      have h₂ := (List.forall_mem_cons.mp hv).2
      obtain rfl := arc_unique e e' h₀ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self)
      exact congrArg₂ (· + ·) (e.pay_eq.symm.trans e'.pay_eq) (ih h' h₁ h₂)

theorem along_unique (ha : Along Λ z X u v q) (hb : Along Λ z X u v r) : q = r := by
  obtain ⟨a,p,h₁,rfl,hp⟩ := ha
  obtain ⟨b,l,h₂,rfl,hl⟩ := hb
  rw [walk_unique h₁ h₂ hp hl]

theorem along_return (ha : Along Λ z X u v q) (hb : Along Λ z X v u r) : q+r = 0 := by
  have h := ha.append hb
  obtain ⟨_,_,_,_,h'⟩ := ha
  exact along_unique h (Along.nil _ _ (h' _ List.mem_cons_self))

theorem Signed.unique (ha : Signed Λ z X u v q) (hb : Signed Λ z X u v r) : q = r := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact along_unique ha hb
  · exact sub_eq_zero.mp (along_return ha hb)
  · exact (sub_eq_zero.mp (along_return hb ha)).symm
  exact neg_injective (along_unique ha hb)

theorem Signed.endpoint (h : Signed Λ z X u v q) : Through X v := by
  rcases h with ⟨_,_,hw,_,hh⟩|⟨_,_,_,_,hh⟩
  · exact hh _ hw.last
  exact hh _ List.mem_cons_self

def costs (c : Setup) (i k : ℤ) (ξ : Sample g) : Set ℝ :=
  {q | ∃ (u v : Vertex) (p : List Vertex) (r a b : ℝ),
    Walk c.Λ ξ.2.1 u v r p ∧ (∀ w ∈ u::p, Sharp.band g c k w) ∧
    Signed c.Λ ξ.2.1 (site c i ξ) (center c i k ξ) u a ∧
    Signed c.Λ ξ.2.1 (site c (i+1) ξ) v (center c (i+1) k ξ) b ∧
    q = c.corrected (mark c i k ξ) (mark c (i+1) k ξ) (a+charge c.Λ u v r+b)}

theorem costs_eq (hg : FrameAt g c) (i k : ℤ) (ξ : Sample g) :
    costs c i k ξ = quotes c i k (fresh (offsets g i k ξ.1).1)
      (fresh (offsets g i k ξ.1).2) (ink i ξ.2) (ink (i+1) ξ.2) := by
  ext q
  simp only [offsets,costs,Set.mem_ofPred_eq,← relative_site hg _ k,← relative_center hg,
    ← relative_mark hg]
  constructor
  · rintro ⟨u,v,p,r,a,b,hw,hb,h₁,h₂,rfl⟩
    let d := fresh (relative g k (ξ.1 i))
    let e := fresh (relative g k (ξ.1 (i+1)))
    have hu : d.Hit c i k (ink i ξ.2) u := h₁.endpoint
    have hv : e.Hit c (i+1) k (ink (i+1) ξ.2) v := h₂.reverse.endpoint
    obtain ⟨a',ha',ha⟩ := hu.arm hg rfl (hb _ List.mem_cons_self)
    obtain ⟨b',hb',hb''⟩ := hv.arm hg rfl (hb _ hw.last)
    obtain rfl := h₁.unique ha'
    have hbe := h₂.unique hb'.reverse
    refine ⟨u,v,p,hu,hv,⟨r,hw,?_⟩,hb⟩
    rw [Setup.cost,Setup.corrected,Setup.corrected,ha,hb'',hbe]
    change charge c.Λ u v r / _ - _ + _ = _
    ring
  rintro ⟨u,v,p,h⟩
  obtain ⟨a,b,r,ha,hb,hw,he⟩ := h.signed hg rfl rfl rfl
  exact ⟨u,v,p,r,a,b,hw,h.2.2.2,ha,hb,he⟩

theorem crossing_minimum (hg : FrameAt g c) (hp : Passable g c) (i k : ℤ) (ξ : Sample g) :
    IsLeast (costs c i k ξ) (crossing c i k ξ) := by
  rw [costs_eq hg,crossing,costAt]
  exact ⟨minimum_mem hg hp _ _ _ _ _ _,fun _ h => csInf_le
    (quotes_finite hg _ _ _ _ _ _).bddBelow h⟩

end
end KPZ.SelectedPaths.Arms
