module

public import KPZ.Response.RefinedReads

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {n : ℕ} {y : Input} {a b c : ℝ}

private theorem flatten_empty {f : Fin n → History} (h : ∀ i, f i = []) :
    (List.ofFn f).flatten = [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,h,ih (fun _ => h _),List.nil_append]

private theorem flatten_order {f g : Fin n → History}
    (ho : ∀ i j, i < j → g i = [] ∨ f j = []) :
    (List.ofFn f).flatten ++ (List.ofFn g).flatten =
      (List.ofFn fun i => f i ++ g i).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (f := fun i => f i.succ) (g := fun i => g i.succ)
      (fun i j h => ho _ _ (Fin.succ_lt_succ_iff.mpr h))
    rw [List.ofFn_succ,List.ofFn_succ (f := g),List.ofFn_succ (f := fun i => f i ++ g i)]
    simp only [List.flatten_cons,List.append_assoc,← he]
    by_cases h : g 0 = []
    · simp [h]
    have hf (j : Fin n) : f j.succ = [] := (ho _ _ (Fin.succ_pos j)).resolve_left h
    rw [flatten_empty hf]
    simp

private theorem ordered_append {f g h : Fin n → History}
    (hs : ∀ i, (f i ++ g i).Sublist (h i)) (ho : ∀ i j, i < j → g i = [] ∨ f j = []) :
    ((List.ofFn f).flatten ++ (List.ofFn g).flatten).Sublist (List.ofFn h).flatten := by
  rw [flatten_order ho]
  exact flatten_sublist hs

private theorem piece_join (hab : a ≤ b) (hbc : b ≤ c) (m : ℤ) (B : Box) (n : ℕ)
    (j : Fin (2^n)) :
    (piece y a b m B n j ++ piece y b c m B n j).Sublist (piece y a c m B n j) := by
  have h : date m n j < date m n (j.val+1) := date_mono _ _ j.val.lt_succ_self
  unfold piece
  split_ifs <;> simp <;> grind

private theorem Regular.unit_join (hy : Regular y) (hab : a ≤ b) (hbc : b ≤ c)
    (m : ℤ) (B : Box) :
    (unit y a b m B ++ unit y b c m B).Sublist (unit y a c m B) := by
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hy.stabilizes a b m B).and
    ((hy.stabilizes b c m B).and (hy.stabilizes a c m B))).exists
  rw [← h₁,← h₂,← h₃,approximation,approximation,approximation]
  refine ordered_append (piece_join hab hbc m B n) ?_
  intro i j hij
  have ht := date_mono m n ((show i.val < j.val from hij).trans j.val.lt_succ_self)
  unfold piece
  split
  next he => exact Or.inr (ite_eq_right fun h => ht.not_ge (h.2.trans he.1))
  exact Or.inl rfl

private theorem Regular.unit_empty (hy : Regular y) (m : ℤ) (B : Box)
    (h : b ≤ m ∨ (m:ℝ)+1 ≤ a) : unit y a b m B = [] := by
  obtain ⟨n,he⟩ := (hy.stabilizes a b m B).exists
  rw [← he,approximation]
  refine flatten_empty fun j => ?_
  have h₁ := date_mono m n (Nat.zero_lt_succ j.val)
  have h₂ := date_mono m n j.isLt
  rw [date_start] at h₁
  rw [date_end] at h₂
  rw [piece,ite_eq_right]
  exact fun hh => h.elim (fun h => h₁.not_ge (hh.2.trans h)) (fun h => h₂.not_ge (h.trans hh.1))

theorem sequence_split {i j k : ℤ} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (y : Input) (a b : ℝ) (B : Box) :
    sequence i k y a b B = sequence i j y a b B ++ sequence j k y a b B := by
  have he : (k-i).toNat = (j-i).toNat + (k-j).toNat := by omega
  unfold sequence
  rw [List.ofFn_congr he,List.ofFn_add,List.flatten_append]
  congr 3
  funext l
  dsimp only [Fin.val_cast,Fin.val_natAdd]
  exact congrArg (fun m => unit y a b m B) (by omega)

private theorem sequence_join (hy : Regular y) (hab : a ≤ b) (hbc : b ≤ c)
    (m l : ℤ) (B : Box) :
    (sequence m l y a b B ++ sequence m l y b c B).Sublist (sequence m l y a c B) := by
  refine ordered_append (fun i => hy.unit_join hab hbc _ B) ?_
  intro i j hij
  have he : ((m + (i.val:ℤ) : ℤ) : ℝ)+1 ≤ ((m + (j.val:ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (show m + (i.val:ℤ)+1 ≤ m + (j.val:ℤ) by omega)
  rcases le_total b ((m+(j.val:ℤ):ℤ):ℝ) with ht|ht
  · exact Or.inr (hy.unit_empty _ _ (Or.inl ht))
  exact Or.inl (hy.unit_empty _ _ (Or.inr (he.trans ht)))

/-- Adjacent reads concatenate in order.  A cut through a ring can
leave that ring out of both adjacent reads. -/
theorem Regular.read_join (hy : Regular y) (hab : a ≤ b) (hbc : b ≤ c) (B : Box) :
    (read y a b B ++ read y b c B).Sublist (read y a c B) := by
  have h₀ := Int.floor_le_ceil b
  have h₁ := Int.floor_mono hab
  have h₂ := Int.ceil_mono hbc
  rw [read,read,read,ite_eq_left hab,ite_eq_left hbc,ite_eq_left (hab.trans hbc)]
  refine List.Sublist.trans (List.Sublist.append ?_ ?_) (sequence_join hy hab hbc _ _ B)
  · rw [sequence_split (h₁.trans h₀) h₂]
    exact List.sublist_append_left _ _
  · rw [sequence_split h₁ (h₀.trans h₂)]
    exact List.sublist_append_right _ _

theorem Regular.read_mono (hy : Regular y) {d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (B : Box) :
    (read y b c B).Sublist (read y a d B) := by
  have hh := (List.sublist_append_right _ _).trans (hy.read_join hab hbc B)
  exact hh.trans ((List.sublist_append_left _ _).trans (hy.read_join (hab.trans hbc) hcd B))

theorem Regular.read_empty (hy : Regular y) (a : ℝ) (B : Box) :
    read y a a B = [] := by
  have h := (hy.read_join (le_refl a) (le_refl a) B).length_le
  rw [List.length_append] at h
  exact List.length_eq_zero_iff.mp (by omega)

end Coordinates

end Response

end
end KPZ
