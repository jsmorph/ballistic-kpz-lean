module

public import KPZ.Delay.Leaders

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d x y j : ℤ} {k l m n : ℕ} {p q r : History} {i : Bool} {b : ℝ}

def neighbor (i : Bool) (x : ℤ) : ℤ := if i then x-1 else x+1

@[simp] theorem neighbor_flip (i : Bool) (x : ℤ) : neighbor (!i) (neighbor i x) = x := by
  cases i <;> simp [neighbor]

theorem leg_top (h : Leg r x y k) :
    ∃ n : ℕ, Leg r x y n ∧ ∀ m : ℕ, Leg r x y m → m ≤ n := by
  classical
  let S := (Finset.range (best r x + 1)).filter (Leg r x y)
  have mem {l : ℕ} (hl : Leg r x y l) : l ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (leg_bound hl)),hl⟩
  have hn : S.Nonempty := ⟨k,mem h⟩
  exact ⟨S.max' hn,(Finset.mem_filter.mp (S.max'_mem hn)).2,fun m hm => S.le_max' m (mem hm)⟩

theorem Leads.keep (h : Leads d b p i x k) (hd : 0 < d) (hj : j ≠ neighbor i x) :
    ∃ m, Leads d b (p ++ [j]) i x m := by
  obtain ⟨m,hm,hmax⟩ := leg_top (h.path.append (Leg.wait [j] x))
  refine ⟨m,hm,?_⟩
  intro l hl
  rw [Reversal.leg_append] at hl
  obtain ⟨y,u,v,hu,hv,hl⟩ := hl
  have hy : if i then x ≤ y else y ≤ x := by
    have he := leg_step hv
    cases i <;> simp only [neighbor, Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;> omega
  obtain ⟨n,hn,he⟩ := h.frontier hd hu hy
  have h₁ : (l:ℝ) ≤ (u:ℝ)+v := by exact_mod_cast hl
  have h₂ : (n:ℝ)+v ≤ m := by exact_mod_cast hmax _ (hn.append hv)
  linarith

theorem Leads.keep_many (h : Leads d b p i x k) (hd : 0 < d) (hq : neighbor i x ∉ q) :
    ∃ m, Leads d b (p ++ q) i x m := by
  induction q generalizing p k with
  | nil => exact ⟨k,by simpa⟩
  | cons j q ih =>
    simp only [List.mem_cons,not_or] at hq
    obtain ⟨m,hm⟩ := h.keep hd (Ne.symm hq.1)
    simpa using ih hm hq.2

def ordinary (b : ℝ) : Prop := ∀ z : ℤ, b ≠ (z:ℝ)

theorem favorable (hb : ordinary b) (d : ℤ) (p : History) :
    ∃ i : Bool, maximum d b p = best p (source d i) + price b i ∧
      best p (source d (!i)) + price b (!i) < maximum d b p := by
  rcases lt_or_gt_of_ne (hb ((best p 0 : ℤ) - best p d)) with h|h
  · push_cast at h
    exact ⟨false,by simp [source,price,maximum,max_eq_left (by linarith : best p d+b ≤ best p 0)],
      by simpa [source,price,maximum,max_eq_left (by linarith : best p d+b ≤ best p 0)]
        using (show best p d+b < best p 0 by linarith)⟩
  · push_cast at h
    exact ⟨true,by simp [source,price,maximum,max_eq_right (by linarith : (best p 0:ℝ) ≤ best p d+b)],
      by simpa [source,price,maximum,max_eq_right (by linarith : (best p 0:ℝ) ≤ best p d+b)]
        using (show (best p 0:ℝ) < best p d+b by linarith)⟩

end
end KPZ.Delay
