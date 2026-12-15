module

public import KPZ.Reference.Point

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}

abbrev Track := ℕ → ℤ
variable {f g : Track}

structure Route (f : Track) (i j : ℤ) (m : ℕ) : Prop where
  initial : f 0 = i
  terminal : f m = j
  step : ∀ k < m, f (k+1) = f k ∨ f (k+1) = f k+1

theorem Route.prefix (hf : Route f i j m) (hr : r ≤ m) : Route f i (f r) r :=
  ⟨hf.initial,rfl,fun t ht => hf.step t (ht.trans_le hr)⟩

theorem Route.ends (hf : Route f i j m) : i ≤ j ∧ j ≤ i + m := by
  induction m generalizing j with
  | zero =>
    have h₀ := hf.initial
    have h₁ := hf.terminal
    omega
  | succ m ih =>
    have h₀ := hf.terminal
    have h₁ := ih (hf.prefix (by omega : m ≤ m+1))
    have h₂ := hf.step m (by omega)
    omega

def price (z : Environment) (f : Track) (m : ℕ) :=
  ∑ k ∈ Finset.range m, (z k (f (k+1))-2)

@[simp] theorem price_zero (z : Environment) (f : Track) : price z f 0 = 0 := by simp [price]

theorem price_succ (z : Environment) (f : Track) (m : ℕ) :
    price z f (m+1) = price z f m + z m (f (m+1)) - 2 := by
  rw [price,Finset.sum_range_succ,price,add_sub_assoc]

theorem Route.bound (hf : Route f i j m) (z : Environment) : price z f m ≤ point z i m j := by
  induction m generalizing j with
  | zero => simp [point]
  | succ m ih =>
    have ht := hf.terminal
    have hr := hf.prefix (Nat.le_succ m)
    have he := hr.ends
    have hi := ih hr
    have hs := hf.step m (by omega)
    simp only [price_succ,ht,point]
    gcongr
    split_ifs with h h'
    · rwa [show j = f m by omega]
    · rwa [show j-1 = f m by omega]
    rcases hs with hs|hs
    · exact le_max_of_le_right (by rwa [← ht,hs])
    · exact le_max_of_le_left (by rwa [← ht,hs,add_sub_cancel_right])

structure Optimal (z : Environment) (f : Track) (i j : ℤ) (m : ℕ)
    : Prop extends Route f i j m where
  score : price z f m = point z i m j

theorem Optimal.extend (h : Optimal z f i j m) {l : ℤ} (hl : l = j ∨ l = j+1)
    (he : point z i (m+1) l = point z i m j + z m l - 2) :
    ∃ g, Optimal z g i l (m+1) := by
  let g (t : ℕ) := if t ≤ m then f t else l
  have hg (t) (ht : t ≤ m) : g t = f t := ite_eq_left ht
  have hv : g (m+1) = l := ite_eq_right (by omega)
  refine ⟨g,⟨⟨(hg _ (by omega)).trans h.initial,hv,?_⟩,?_⟩⟩
  · intro t ht
    rcases lt_or_eq_of_le (show t ≤ m by omega) with ht|rfl
    · rw [hg t ht.le,hg _ ht]
      exact h.step _ ht
    rw [hv,hg _ le_rfl,h.terminal]
    exact hl
  have hi : price z g m = price z f m := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hg _ (Finset.mem_range.mp hk)]
  rw [price_succ,hi,h.score,hv,he]

theorem optimal (z : Environment) (h : i ≤ j) (h' : j ≤ i+m) :
    ∃ f, Optimal z f i j m := by
  induction m generalizing j with
  | zero =>
    have he : j = i := by omega
    subst j
    exact ⟨fun _ => i,⟨⟨rfl,rfl,fun _ h => by omega⟩,by simp [point]⟩⟩
  | succ m ih =>
    by_cases ha : j = i
    · obtain ⟨f,hf⟩ := ih (j := j) h (by omega)
      exact hf.extend (Or.inl rfl) (by simp only [point,ite_eq_left ha])
    by_cases hb : j = i+m+1
    · obtain ⟨f,hf⟩ := ih (j := j-1) (by omega) (by omega)
      exact hf.extend (Or.inr (by omega)) (by simp only [point,ite_eq_right ha,ite_eq_left hb])
    rcases le_total (point z i m (j-1)) (point z i m j) with ht|ht
    · obtain ⟨f,hf⟩ := ih (j := j) h (by omega)
      exact hf.extend (Or.inl rfl) (by simp only [point,ite_eq_right ha,ite_eq_right hb,max_eq_right ht])
    obtain ⟨f,hf⟩ := ih (j := j-1) (by omega) (by omega)
    exact hf.extend (Or.inr (by omega)) (by simp only [point,ite_eq_right ha,ite_eq_right hb,max_eq_left ht])

end
end KPZ.ReferenceSpatial
