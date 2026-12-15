module

public import KPZ.ReferenceSpatial.Path

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {f g : Track}

def delay (s : ℕ) (z : Environment) : Environment := fun r j => z (s+r) j

def later (s : ℕ) (f : Track) : Track := fun k => f (s+k)

theorem Route.suffix (h : Route f i j (s+t)) : Route (later s f) (f s) j t := by
  refine ⟨rfl,h.terminal,fun r hr => ?_⟩
  exact h.step (s+r) (by omega)

theorem price_split (z : Environment) (f : Track) (s t : ℕ) :
    price z f (s+t) = price z f s + price (delay s z) (later s f) t := by
  simp only [price,Finset.sum_range_add,delay,later,Nat.cast_add,Nat.add_assoc]

def join (s : ℕ) (f g : Track) : Track := fun k => if k ≤ s then f k else g (k-s)

theorem join_left (h : r ≤ s) (f g : Track) : join s f g r = f r := ite_eq_left h

theorem join_right (h : f s = g 0) (r : ℕ) : join s f g (s+r) = g r := by
  rcases r.eq_zero_or_pos with hr|hr
  · rw [hr,add_zero,join_left le_rfl,h]
  simp only [join,ite_eq_right (by omega : ¬s+r ≤ s),Nat.add_sub_cancel_left]

theorem Route.joined (hf : Route f i j s) (hg : Route g j k t) :
    Route (join s f g) i k (s+t) := by
  have he := hf.terminal.trans hg.initial.symm
  refine ⟨(join_left (Nat.zero_le _) _ _).trans hf.initial,
    (join_right he _).trans hg.terminal,?_⟩
  intro r hr
  rcases lt_or_ge r s with h|h
  · rw [join_left h,join_left h.le]
    exact hf.step r h
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,join_right he,join_right he]
  exact hg.step q (by omega)

theorem price_join (z : Environment) (h : f s = g 0) (t : ℕ) :
    price z (join s f g) (s+t) = price z f s + price (delay s z) g t := by
  rw [price_split]
  have he : later s (join s f g) = g := funext (join_right h)
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [join_left (Finset.mem_range.mp hk)]

theorem point_split_lower (z : Environment) (h₁ : i ≤ j) (h₂ : j ≤ i+s)
    (h₃ : j ≤ k) (h₄ : k ≤ j+t) :
    point z i s j + point (delay s z) j t k ≤ point z i (s+t) k := by
  obtain ⟨f,hf⟩ := optimal z h₁ h₂
  obtain ⟨g,hg⟩ := optimal (delay s z) h₃ h₄
  have hi := (hf.toRoute.joined hg.toRoute).bound z
  rwa [price_join _ (hf.terminal.trans hg.initial.symm),hf.score,hg.score] at hi

theorem Optimal.split (h : Optimal z f i k (s+t)) :
    Optimal z f i (f s) s ∧ Optimal (delay s z) (later s f) (f s) k t := by
  have hl := h.toRoute.prefix (show s ≤ s+t by omega)
  have hr := h.toRoute.suffix
  have he := point_split_lower z hl.ends.1 hl.ends.2 hr.ends.1 hr.ends.2
  rw [← h.score,price_split] at he
  exact ⟨⟨hl,le_antisymm (hl.bound _) (by linarith only [he,hr.bound (delay s z)])⟩,
    ⟨hr,le_antisymm (hr.bound _) (by linarith only [he,hl.bound z])⟩⟩

end
end KPZ.ReferenceSpatial
