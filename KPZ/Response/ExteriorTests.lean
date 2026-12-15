module

public import KPZ.Response.Matching

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {S T : Set Tile} {p q u v : Points} {w : Window}

theorem SameOutside.mono (h : SameOutside S p q) (hs : S ⊆ T) : SameOutside T p q :=
  ⟨h.1,h.2.1,h.2.2.1.mono (Set.compl_subset_compl.mpr hs),
    h.2.2.2.mono (Set.compl_subset_compl.mpr hs)⟩

theorem SameOutside.symm (h : SameOutside S p q) : SameOutside S q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

theorem SameOutside.trans (h : SameOutside S p q) (h' : SameOutside S q u) :
    SameOutside S p u :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.1.trans h'.2.2.1,h.2.2.2.trans h'.2.2.2⟩

theorem sameOutside_replace (S : Set Tile) (p : Points) (u : Pair) :
    SameOutside S p (replace S p u) :=
  ⟨rfl,rfl,(fill_eqOn_compl S p.1.2 u.1).symm,(fill_eqOn_compl S p.2.2 u.2).symm⟩

theorem sameOutside_exchange (S : Set Tile) (p : Points) : SameOutside S p (exchange S p) :=
  ⟨rfl,rfl,(fill_eqOn_compl S p.1.2 p.2.2).symm,(fill_eqOn_compl S p.2.2 p.1.2).symm⟩

private theorem exterior_read {c d : Center} {y z : Input} (hc : c = d)
    (hy : Set.EqOn y z w.holeᶜ) (e : Experiment) (N : ℝ≥0) :
    Agree e e N w (c,y) (d,z) := by
  subst d
  have h (s t : ℝ) (ht : t ≤ -(w.height:ℝ) ∨ (w.height:ℝ) ≤ s) :
      field c.1 y (s,t) = field c.1 z (s,t) := by
    have he : read y s t = read z s t := by
      funext B
      refine local_read fun m hl hr x _ => hy ?_
      intro hi
      obtain ⟨h₁,h₂,_⟩ := hi
      rcases ht with ht|hs
      · have hh := Int.ceil_mono ht
        rw [Int.ceil_neg,Int.floor_natCast] at hh
        exact (hr.trans_le hh).not_ge h₁
      · have hh := Int.floor_mono hs
        rw [Int.floor_natCast] at hh
        exact (hh.trans hl).not_gt h₂
    exact congrArg (relabel (Equiv.addRight c.1).symm) he
  have h₁ := h (-c.2) (-w.height) (.inl le_rfl)
  have h₂ := h w.height ((N:ℝ)-c.2) (.inr le_rfl)
  exact ⟨⟨0,by simp [Prizes.Prefix,frame,h₁]⟩,⟨0,by simp [Prizes.Prefix,frame,h₁]⟩,
    0,by simp [CutFrame.Suffix,frame,h₂]⟩

theorem SameOutside.stable (h : SameOutside w.hole p q) (e f : Experiment) (N : ℝ≥0) :
    Stable e f N w p q :=
  ⟨exterior_read h.1 h.2.2.1 e N,exterior_read h.2.1 h.2.2.2 f N⟩

theorem SameOutside.stable_iff (h : SameOutside w.hole p q) (h' : SameOutside w.hole u v)
    (e f : Experiment) (N : ℝ≥0) : Stable e f N w p u ↔ Stable e f N w q v := by
  have a := h.stable e f N
  have b := h'.stable e f N
  exact ⟨fun c => ⟨a.1.symm.trans (c.1.trans b.1),a.2.symm.trans (c.2.trans b.2)⟩,
    fun c => ⟨a.1.trans (c.1.trans b.1.symm),a.2.trans (c.2.trans b.2.symm)⟩⟩

def Outside (S : Set Tile) (A : Set Points) : Prop :=
  ∀ ⦃p q⦄, SameOutside S p q → (p ∈ A ↔ q ∈ A)

theorem Outside.inter {A B : Set Points} (ha : Outside S A) (hb : Outside S B) :
    Outside S (A ∩ B) := fun _ _ h => and_congr (ha h) (hb h)

theorem passes_outside (S : Set Tile) (A : Set Points) : Outside S (passes S A) :=
  fun _ _ h => h.passes_iff A

end Coordinates

end Response

end
end KPZ
