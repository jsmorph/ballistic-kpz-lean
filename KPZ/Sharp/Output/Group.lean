module

public import KPZ.Sharp.Slot

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower
open scoped Classical

def width : ℕ := 20000

def batch : ℕ := 100000

structure Groups (c : Setup) where
  start : Inputs → Prop
  meas : Measurable start
  localize : Uses (box c.f 0 100000) start
  separate : ∀ ω i j, start (later c i ω) → start (later c j ω) →
    i < j → i+(width:ℤ) ≤ j

namespace Groups

variable {c : Setup} (r : Groups c) {ω η : Inputs} {i j k : ℤ}

def size (ω : Inputs) : ℕ := if r.start ω then width else 1

def active (ω : Inputs) :=
  ∀ n : ℕ, 1 ≤ n → n < width → ¬r.start (later c (-(n:ℤ)) ω)

def next (ω : Inputs) (i : ℤ) := i + r.size (later c i ω)

theorem positive (ω : Inputs) : 0 < r.size ω := by
  unfold size
  split <;> decide

theorem bound (ω : Inputs) : r.size ω ≤ width := by
  unfold size
  split <;> decide

theorem advance (ω : Inputs) (i : ℤ) : i < r.next ω i := by
  have := r.positive (later c i ω)
  unfold next
  omega

theorem next_bound (ω : Inputs) (i : ℤ) : r.next ω i ≤ i+(width:ℤ) :=
  add_le_add le_rfl (by exact_mod_cast r.bound _)

theorem next_add (ω : Inputs) (i j : ℤ) :
    r.next ω (i+j) = r.next (later c j ω) i + j := by
  rw [next,next,later_add,add_right_comm]

theorem active_iff (ω : Inputs) (i : ℤ) :
    r.active (later c i ω) ↔ ∀ j, j < i → i < j+(width:ℤ) → ¬r.start (later c j ω) := by
  constructor
  · intro h j h₁ h₂
    have he := h (i-j).toNat (by omega) (by omega)
    rwa [later_add,show -↑(i-j).toNat+i = j by omega] at he
  intro h n hn hn'
  rw [later_add]
  exact h _ (by omega) (by omega)

theorem starts_active (h : r.start (later c i ω)) : r.active (later c i ω) := by
  rw [r.active_iff]
  exact fun j hj hj' hr => hj'.not_ge (r.separate _ _ _ hr h hj)

theorem next_active (h : r.active (later c i ω)) : r.active (later c (r.next ω i) ω) := by
  rw [r.active_iff] at h ⊢
  intro j hj ht hh
  rw [next,size] at hj ht
  by_cases hs : r.start (later c i ω)
  · rw [ite_eq_left hs] at hj ht
    rcases lt_trichotomy j i with h₁|rfl|h₁
    · exact h j h₁ (by omega) hh
    · omega
    exact hj.not_ge (r.separate ω i j hs hh h₁)
  · rw [ite_eq_right hs] at hj ht
    by_cases he : j = i
    · exact hs (he ▸ hh)
    exact h j (by omega) (by omega) hh

theorem next_le (h : r.active (later c j ω)) (hi : i < j) : r.next ω i ≤ j := by
  rw [r.active_iff] at h
  rw [next,size]
  split
  next hs => exact le_of_not_gt (fun hj => h i hi hj hs)
  omega

theorem cover (ω : Inputs) (k : ℤ) :
    ∃ i, r.active (later c i ω) ∧ i ≤ k ∧ k < r.next ω i := by
  by_cases h : r.active (later c k ω)
  · exact ⟨k,h,le_rfl,r.advance _ _⟩
  rw [r.active_iff] at h
  push Not at h
  obtain ⟨i,h₁,h₂,h₃⟩ := h
  exact ⟨i,r.starts_active h₃,h₁.le,by rw [next,size,ite_eq_left h₃]; exact h₂⟩

theorem measurable_size : Measurable r.size :=
  Measurable.ite (measurableSet_setOfPred.mpr r.meas) measurable_const measurable_const

theorem measurable_active : Measurable r.active :=
  Measurable.forall fun _ => Measurable.forall fun _ => Measurable.forall fun _ =>
    (r.meas.comp (later_law _ _).measurable).not

theorem size_uses : Uses (box c.f 0 100000) r.size :=
  r.localize.comp (fun p => if p then width else 1)

theorem active_uses : Uses (box c.f 0 120000) r.active := by
  intro ω η he
  have hh (n : ℕ) (hn : n < width) : r.start (later c (-(n:ℤ)) ω) =
      r.start (later c (-(n:ℤ)) η) := by
    have ht : |-(n:ℤ)| ≤ ((width:ℕ):ℤ) := by rw [abs_neg,Int.abs_natCast]; omega
    exact slot_near r.localize ht ω η he
  apply propext
  exact ⟨fun h n hi hj => by rw [← hh n hj]; exact h n hi hj,
    fun h n hi hj => by rw [hh n hj]; exact h n hi hj⟩

end Groups

end
end KPZ.Sharp.Output
