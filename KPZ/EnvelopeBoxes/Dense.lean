module

public import KPZ.EnvelopeBoxes.Trim

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath
variable {w : ℝ → Slice} {b c d L T r : ℝ} {B : Box}

def times (r e : ℝ) : Set ℝ :=
  insert e (insert (e-r/2) (Set.range ((↑) : ℚ → ℝ) ∪ Set.range (fun q : ℚ => (q:ℝ)+r/2)))

theorem times_countable (r e : ℝ) : (times r e).Countable :=
  (((countable_range _).union (countable_range _)).insert _).insert _

theorem rational (r e : ℝ) (q : ℚ) : (q:ℝ) ∈ times r e :=
  Or.inr (Or.inr (Or.inl ⟨q,rfl⟩))

private theorem choose_end (he : b ≤ d) (hδ : 0 < u) (r : ℝ) :
    ∃ y ∈ times r d, b ≤ y ∧ y < b+u ∧ y ≤ d := by
  rcases he.eq_or_lt with rfl|hb
  · exact ⟨_,Set.mem_insert _ _,le_rfl,by linarith,le_rfl⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right b hδ) hb)
  exact ⟨q,rational _ _ _,hq.le,(lt_min_iff.mp hq').1,(lt_min_iff.mp hq').2.le⟩

theorem pair_approx (h : Pair T r m s B a b x y) (hab : a < b) (hu : 0 < u) :
    ∃ c ∈ times r (s+T*r), ∃ d ∈ times r (s+T*r),
      Pair T r m s B c d x y ∧ a ≤ c ∧ c ≤ b ∧ b ≤ d ∧ c < a+u ∧ d < b+u := by
  obtain ⟨hx,hy,h₁,_,h₂,h₃,h₄⟩ := h
  by_cases h' : x=y ∨ r/2 < b-a
  · let v := if x=y then b else b-r/2
    have h₅ : a < v := by
      unfold v
      split_ifs with he
      · exact hab
      linarith only [h'.resolve_left he]
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min h₅ (lt_min hab (lt_add_of_pos_right a hu)))
    obtain ⟨hq₁,hq₂,hq₃⟩ := (lt_min_iff.mp hq').imp_right lt_min_iff.mp
    obtain ⟨d,hd,hb,hd',he⟩ := choose_end h₂ (sub_pos.mpr hq) r
    refine ⟨q,rational _ _ _,d,hd,⟨hx,hy,h₁.trans hq.le,hq₂.le.trans hb,he,
      by linarith,?_⟩,hq.le,hq₂.le,hb,hq₃,by linarith⟩
    by_cases hxy : x=y
    · exact Or.inl hxy
    simp only [v,ite_eq_right hxy] at hq₁
    exact Or.inr ⟨by linarith,(h₄.resolve_left hxy).2⟩
  obtain ⟨hv,hx'⟩ := h₄.resolve_left (fun h => h' (Or.inl h))
  have hh : b-a = r/2 := le_antisymm (not_lt.mp (fun h => h' (Or.inr h))) hv
  rcases h₂.eq_or_lt with hb|hb
  · have ha : a = s+T*r-r/2 := by linarith
    exact ⟨a,by rw [ha];exact Or.inr (Set.mem_insert _ _),
      b,by rw [hb];exact Set.mem_insert _ _,
      ⟨hx,hy,h₁,hab.le,h₂,h₃,h₄⟩,le_rfl,hab.le,le_rfl,by linarith,by linarith⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show a < s+T*r-r/2 by linarith)
    (lt_min hab (lt_add_of_pos_right a hu)))
  obtain ⟨hq₁,hq₂,hq₃⟩ := (lt_min_iff.mp hq').imp_right lt_min_iff.mp
  exact ⟨q,rational _ _ _,(q:ℝ)+r/2,Or.inr (Or.inr (Or.inr ⟨q,rfl⟩)),
    ⟨hx,hy,h₁.trans hq.le,by linarith,by linarith,by linarith,Or.inr ⟨by linarith,hx'⟩⟩,
    hq.le,hq₂.le,by linarith,hq₃,by linarith⟩

end
end KPZ.EnvelopeBoxes
