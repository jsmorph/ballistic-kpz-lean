module

public import KPZ.Triangle.Interlace

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}
variable {t : Table (2*m)} {w : Strip m} {x : Row m}

theorem entry_upper (t : Table (2*m)) (h : i ≤ j) (ha : i+j < 2*m) :
    entry (t ∘ center) (t ∘ upper) i j = read t i j := by
  rw [read,dite_eq_left ha]
  rcases h.eq_or_lt with rfl|h
  · rw [entry_diag _ _ (by omega)];rfl
  exact entry_side _ _ (⟨(i,j),h,ha⟩ : Side m)

theorem entry_lower (t : Table (2*m)) (h : i ≤ j) (ha : i+j < 2*m) :
    entry (t ∘ center) (t ∘ lower) i j = read t j i := by
  rw [read,dite_eq_left (show j+i < 2*m by omega)]
  rcases h.eq_or_lt with rfl|h
  · rw [entry_diag _ _ (by omega)];rfl
  exact entry_side _ _ (⟨(i,j),h,ha⟩ : Side m)

theorem pattern_iff :
    t ∈ pattern (2*m) u ↔ Fan u (t ∘ center) (t ∘ upper) ∧ Fan u (t ∘ center) (t ∘ lower) := by
  constructor
  · rintro ⟨⟨hn,hm⟩,hu⟩
    have he (i j : ℕ) (hi : i+j < 2*m) : read t i j ∈ Icc 0 u := by
      rw [read,dite_eq_left hi]
      exact ⟨hn _,hu _⟩
    constructor <;> constructor
    · intro i j hi hj
      rw [entry_upper _ hi hj]
      exact he _ _ hj
    · intro i j hi hj
      rw [entry_upper _ hi (by omega),entry_upper _ (by omega) (by omega)]
      exact (hm i j hj).2
    · intro i j hi hj
      rw [entry_upper _ hi.le (by omega),entry_upper _ (by omega) (by omega)]
      exact (hm i j hj).1
    · intro i j hi hj
      rw [entry_lower _ hi hj]
      exact he _ _ (by omega)
    · intro i j hi hj
      rw [entry_lower _ hi (by omega),entry_lower _ (by omega) (by omega)]
      exact (hm j i (by omega)).1
    intro i j hi hj
    rw [entry_lower _ hi.le (by omega),entry_lower _ (by omega) (by omega)]
    exact (hm j i (by omega)).2
  rintro ⟨ha,hb⟩
  have he (p : Node (2*m)) : t p ∈ Icc 0 u := by
    rw [← read_eq t p]
    have hp := p.property
    rcases le_total p.1.1 p.1.2 with h|h
    · rw [← entry_upper _ h hp]
      exact ha.bounded _ _ h hp
    rw [← entry_lower _ h (by omega)]
    exact hb.bounded _ _ h (by omega)
  refine ⟨⟨fun p => (he p).1,?_⟩,fun p => (he p).2⟩
  intro i j hij
  constructor
  · rcases lt_or_ge i j with h|h
    · rw [← entry_upper _ h.le (by omega),← entry_upper _ (by omega) (by omega)]
      exact ha.south _ _ h hij
    rw [← entry_lower _ h (by omega),← entry_lower _ (by omega) (by omega)]
    exact hb.east _ _ h (by omega)
  rcases lt_or_ge j i with h|h
  · rw [← entry_lower _ h.le (by omega),← entry_lower _ (by omega) (by omega)]
    exact hb.south _ _ h (by omega)
  rw [← entry_upper _ h (by omega),← entry_upper _ (by omega) (by omega)]
  exact ha.east _ _ h hij

end
end KPZ.Triangle
