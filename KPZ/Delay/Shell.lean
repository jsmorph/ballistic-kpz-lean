module

public import KPZ.Delay.Injection

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {M k m : ℕ} {j : ℤ} {r s w : History} {B R : Box}

def shell (j : ℤ) (k : ℕ) : Box := {j - (k+2:ℕ),j + (k+2:ℕ)}

def Clear (j : ℤ) (k : ℕ) (r : History) := ∀ x ∈ shell j k, x ∉ r

def Selected (j : ℤ) (k : ℕ) (r : History) :=
  Clear j k r ∧ ∀ l, l < k → ¬ Clear j l r

theorem shell_pairwise (j : ℤ) : Pairwise (fun k m => Disjoint (shell j k) (shell j m)) := by
  intro k m h
  rw [Finset.disjoint_left]
  intro x hx hy
  simp [shell] at hx hy
  omega

theorem Selected.unique (h : Selected j k r) (g : Selected j m r) : k = m :=
  le_antisymm (le_of_not_gt fun e => h.2 _ e g.1) (le_of_not_gt fun e => g.2 _ e h.1)

theorem Selected.mono (h : Selected j k r) (g : ∀ x, x ∈ r ↔ x ∈ s) : Selected j k s := by
  have he (l : ℕ) : Clear j l r ↔ Clear j l s := by simp only [Clear,g]
  exact ⟨(he k).mp h.1,fun l hl hc => h.2 l hl ((he l).mpr hc)⟩

theorem Clear.split (h : Clear j k r) (hr : ∀ x ∈ r, x ∈ R) : Split (window j (k+1)) R r := by
  refine ⟨hr,?_⟩
  intro x hx hx' i hi
  have h₁ : x ∉ shell j k := fun h₀ => h x h₀ hx
  simp only [shell,Finset.mem_insert,Finset.mem_singleton] at h₁
  rw [mem_window] at hx' hi
  unfold Far
  omega

theorem mem_match (hr : ∀ x ∈ r, x ∈ R)
    (hB : B ⊆ R) (hb : restrict B w = restrict B r)
    (hc : restrict (R \ B) w = restrict (R \ B) r) :
    ∀ x, x ∈ r ↔ x ∈ restrict R w := by
  intro x
  rw [mem_restrict]
  by_cases hx : x ∈ B
  · have ha : x ∈ w ↔ x ∈ r := by
      simpa only [mem_restrict,hx,and_true] using congrArg (fun r => x ∈ r) hb |>.to_iff
    simp only [ha,hB hx,and_true]
  by_cases hy : x ∈ R
  · have ha : x ∈ w ↔ x ∈ r := by
      simpa only [mem_restrict,Finset.mem_sdiff,hy,hx,not_false_eq_true,and_true] using
        congrArg (fun r => x ∈ r) hc |>.to_iff
    simp only [ha,hy,and_true]
  exact ⟨fun h => (hy (hr x h)).elim,fun h => (hy h.2).elim⟩

theorem inserted {e : ℤ} {a c : History} (he : e ∉ B) (hj : j ∈ B) :
    let v := restrict B a ++ j :: e :: e :: restrict B c
    (∀ i ∈ v, i ∈ insert e B) ∧ v.length = (restrict B (a ++ j::c)).length + 2 ∧
      restrict B v = restrict B (a ++ j::c) := by
  dsimp only
  constructor
  · intro x hx
    simp only [List.mem_append,List.mem_cons,mem_restrict] at hx
    simp only [Finset.mem_insert]
    grind
  rw [restrict_append,restrict_cons,ite_eq_left hj]
  constructor
  · simp only [List.length_append,List.length_cons]
    omega
  simp only [restrict_append,restrict_cons,he,hj,↓reduceIte,restrict_restrict le_rfl]

end
end KPZ.Delay
