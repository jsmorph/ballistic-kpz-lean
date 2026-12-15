module

public import KPZ.Sharp.Field

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

variable {c : Setup} {g : Grid} {i k : ℤ} {ω η : Inputs} {a b v : Vertex}
  {u : Fin g.rows} {q A B : ℝ} {p : List Vertex}

theorem phase_bounds (a : Fin g.rows) :
    0 ≤ (a.val:ℝ)*g.σ ∧ (a.val:ℝ)*g.σ < 1 := by
  have := g.σ_pos
  refine ⟨by positivity,?_⟩
  rw [mul_comm,← g.σ_mul]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast a.isLt) g.σ_pos

theorem Link.near (h : Link g c 0 u ω a b q p) (hg : FrameAt g c) (hv : v ∈ a::p) :
    Lattice.distance 0 (c.tile v) ≤ 8 := by
  obtain ⟨hl,hr,hs,ht⟩ := h.bounds hg hv
  simp only [levelTime,Int.cast_zero,Int.cast_one,zero_add,mul_zero,mul_one,Int.cast_natCast,
    along] at hl hr hs ht
  rw [distance_bounds,Setup.tile]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,Nat.cast_ofNat]
  have hb := phase_bounds u
  have hm := time_bounds c v
  have hn := space_bounds c v
  constructor <;> rw [← Int.cast_le (R := ℝ),Int.cast_abs,abs_le] <;> push_cast <;> constructor <;>
    linarith only [hl,hr,hs,ht,hb,hm,hn,g.s_le,g.s_pos]

theorem Link.row_bound (h : Link g c 0 u ω a b q p) (hg : FrameAt g c) (hv : v ∈ a::p)
    (hi : 0 ≤ i) (hj : i ≤ 1) : |c.row v - (tile i 0).1| < ((10:ℕ):ℤ) := by
  have h₁ := (distance_bounds.mp (h.near hg hv)).1
  simp only [Setup.tile,Prod.fst_zero,tile,abs_le,abs_lt] at h₁ ⊢
  omega

theorem wall_transfer (he : ∀ x ∈ box c.f 0 200, Agree ω η x)
    (hi : 0 ≤ i) (hj : i ≤ 1) (hr : |c.row v - (tile i 0).1| < ((10:ℕ):ℤ))
    (hw : OnWall c i ω v) : OnWall c i η v ∧ labelAt c i v ω = labelAt c i v η := by
  have hb : c.base (tile i 0) ∈ box c.f (c.base 0) 1 := by
    rw [c.base_near,distance_bounds,tile]; simp [abs_le]; omega
  rw [c.base_zero] at hb
  have hh : ∀ x ∈ box c.f (c.base (tile i 0)) (10+101), Agree ω η x := by
    intro x hx
    exact he _ (box_mono c.drift.le (by decide) (box_add hb hx))
  have ht := c.on_in_window true hr.le ω η (fun x hx =>
    hh _ (box_mono c.drift.le (by decide) hx))
  exact ⟨ht.mp hw,congrArg (Marked.mk v) (c.value_uses true hr.le ω η hh)⟩

theorem Link.transfer (h : Link g c 0 u ω a b q p) (hg : FrameAt g c)
    (he : ∀ x ∈ box c.f 0 200, Agree ω η x) : Link g c 0 u η a b q p := by
  obtain ⟨ha,ea⟩ := wall_transfer he (le_refl 0) (by decide)
    (h.row_bound hg List.mem_cons_self (le_refl 0) (by decide)) h.1
  obtain ⟨hb,eb⟩ := wall_transfer he (i := 0+1) (by decide) (by decide)
    (h.row_bound hg h.last (by decide) (by decide)) h.2.1
  refine ⟨ha,hb,?_,h.2.2.2⟩
  rw [← ea,← eb]
  refine h.2.2.1.transfer fun v hv => he _ ?_
  have ht := box_add (c.base_near.mpr (h.near hg hv)) (c.cell_tile v)
  rw [c.base_zero] at ht
  exact box_mono c.drift.le (by decide) ht

theorem edge_uses (hg : FrameAt g c) (u : Fin g.rows) (A B : ℝ) :
    Uses (box c.f 0 200) (edge g c 0 u A B) := by
  have aux : ∀ ω η : Inputs, (∀ x ∈ box c.f 0 200, Agree ω η x) →
      edge g c 0 u A B η ≤ edge g c 0 u A B ω := by
    intro ω η he
    apply le_csInf (offers_nonempty _ _ _ _ _ _ _)
    rintro x (rfl|⟨a,b,q,p,hl,rfl⟩)
    · exact edge_le _ _ _ _ _ _ _
    exact (hl.transfer hg he).le A B
  intro ω η he
  exact le_antisymm (aux _ _ fun x hx => ⟨(he x hx).1.symm,(he x hx).2.symm⟩) (aux _ _ he)

end
end KPZ.Sharp
