module

public import KPZ.Penalty.Maxima
public import KPZ.Penalty.Law
public import KPZ.GridPart

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real
open scoped NNReal
noncomputable section

variable {n : ℕ} {x : ℤ} {B : Box} {ω : Slice}

theorem bit_iff (hc : Consistent ω) (hx : x ∈ B) : bits ω x = true ↔ x ∈ ω B := by
  rw [bits, ← hc {x} B (Finset.singleton_subset_iff.mpr hx)]
  simp only [restrict,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨hi,he⟩ := List.mem_filter.mp hi
    simp at he
    exact he ▸ hi
  · intro h e
    have hm : x ∈ List.filter (fun i => decide (i ∈ ({x} : Box))) (ω B) :=
      List.mem_filter.mpr ⟨h,by simp⟩
    rw [e] at hm
    contradiction

theorem lift_step (Λ : ℕ) (a : Move) (hc : Consistent ω) (hx : x ∈ B)
    (ha : bits ω x = true ∨ a = .stay) :
    ∃ w, Path (ω B) x w ∧ endpoint x w = a.dest x ∧ pay Λ (bits ω) x a ≤ score w := by
  cases h : bits ω x with
  | false =>
    obtain rfl := ha.resolve_left (by simp [h])
    obtain ⟨w,hw,he,_,_⟩ := (Path.nil x).insert (List.nil_sublist (ω B))
    exact ⟨w,hw,he,by simp [pay,h]⟩
  | true =>
    have hp : Path [x] x [a] := .act a (.nil _)
    obtain ⟨w,hw,he,hs,_⟩ := hp.insert (List.singleton_sublist.mpr ((bit_iff hc hx).mp h))
    simp only [score,add_zero] at hs
    exact ⟨w,hw,he,by simpa [pay,h] using hs⟩

def layers (ω : Fin n → Slice) : Block n := fun i => bits (ω i)

def suffix (i : ℕ) (ω : Fin n → Slice) := layers (part (i+1) (n-(i+1)) ω)

def continuation (Λ : ℕ) (p : ℝ) (i : ℕ) (x : ℤ) (ω : Fin n → Slice) : ℝ :=
  if i < n then |p| - Λ +
    max (tilt Λ (suffix i ω) (x-1) p) (tilt Λ (suffix i ω) (x+1) p)
  else 0

theorem part_tail (i k : ℕ) (ω : Fin (n+1) → Slice) :
    part (i+1) k ω = part i k (Fin.tail ω) := by
  funext j
  by_cases hj : i + j.val < n
  · simp only [part,dite_eq_left hj,dite_eq_left (by omega : i+1+j.val < n+1),Fin.tail]
    congr 2
    omega
  simp [part,hj,show ¬ i+1+j.val < n+1 by omega]

theorem continuation_tail (Λ : ℕ) (p : ℝ) (i : ℕ) (x : ℤ) (ω : Fin (n+1) → Slice) :
    continuation Λ p (i+1) x ω = continuation Λ p i x (Fin.tail ω) := by
  unfold continuation suffix
  rw [show n+1-(i+1+1) = n-(i+1) by omega,part_tail]
  simp only [Nat.succ_lt_succ_iff]

theorem prefix_head (ω : Fin (n+1) → Slice) (B : Box) (i : ℕ) (hi : i ≤ n) :
    collapse (part 0 (i+1) ω) B = ω 0 B ++ collapse (part 0 i (Fin.tail ω)) B := by
  unfold collapse
  rw [slices_part (by omega),slices_part (by omega)]
  simp [slices,List.ofFn_succ,Fin.tail]


theorem continuation_zero (Λ : ℕ) (p : ℝ) (x : ℤ) (ω : Fin (n+1) → Slice) :
    continuation Λ p 0 x ω = |p| - Λ +
      max (tilt Λ (layers (Fin.tail ω)) (x-1) p) (tilt Λ (layers (Fin.tail ω)) (x+1) p) := by
  unfold continuation suffix
  rw [ite_eq_left (by omega),show n+1-(0+1) = n by omega,part_tail,part_self]

theorem unpaid_step (Λ : ℕ) (p : ℝ) (ω : Fin (n+1) → Slice) (x : ℤ) (u : Word (n+1))
    (h : ¬ (bits (ω 0) x = true ∨ u 0 = .stay)) :
    reward Λ (layers ω) x u + p*offset u ≤ continuation Λ p 0 x ω := by
  have h₀ : bits (ω 0) x = false := Bool.eq_false_of_not_eq_true (not_or.mp h).1
  have ht := reward_le_tilt Λ (layers (Fin.tail ω)) ((u 0).dest x) p (Fin.tail u)
  rw [continuation_zero,reward_succ,offset_succ,Int.cast_add]
  have e : Fin.tail (layers ω) = layers (Fin.tail ω) := rfl
  rw [e,show layers ω 0 = bits (ω 0) from rfl,pay,ite_eq_right (by simp [h₀]),ite_eq_right (not_or.mp h).2]
  have hd : p*((u 0).dest 0:ℝ) ≤ |p| := by
    cases u 0 <;> simp [Move.dest,neg_le_abs,le_abs_self]
  have he : tilt Λ (layers (Fin.tail ω)) ((u 0).dest x) p ≤
      max (tilt Λ (layers (Fin.tail ω)) (x-1) p) (tilt Λ (layers (Fin.tail ω)) (x+1) p) := by
    cases ha : u 0 with
    | stay => exact False.elim ((not_or.mp h).2 ha)
    | left => exact le_max_left _ _
    | right => exact le_max_right _ _
  linarith

theorem cut_word (Λ : ℕ) (p : ℝ) {ω : Fin n → Slice} (hω : ∀ i, Consistent (ω i))
    (hx : window x n ⊆ B) (u : Word n) :
    ∃ i ≤ n, ∃ w, Path (collapse (part 0 i ω) B) x w ∧
      reward Λ (layers ω) x u + p*offset u ≤ (score w:ℝ) + p*((endpoint x w:ℝ)-x) +
        continuation Λ p i (endpoint x w) ω := by
  induction n generalizing x with
  | zero =>
    refine ⟨0,le_rfl,[],?_,?_⟩
    · simp [collapse,slices,Path.nil]
    simp [score,endpoint,continuation]
  | succ n ih =>
    by_cases h : bits (ω 0) x = true ∨ u 0 = .stay
    · have hx' : window ((u 0).dest x) n ⊆ B := by
        apply Finset.Subset.trans _ hx
        intro y hy
        rw [mem_window] at hy ⊢
        cases hu : u 0 <;> rw [hu] at hy <;> simp only [Move.dest] at hy <;> omega
      obtain ⟨w,hw,he,hs⟩ := lift_step Λ (u 0) (hω 0) (hx (by simp)) h
      obtain ⟨i,hi,v,hv,hr⟩ := ih (ω := Fin.tail ω) (fun j => hω j.succ) hx' (Fin.tail u)
      refine ⟨i+1,by omega,w++v,?_,?_⟩
      · rw [prefix_head ω B i hi]
        exact hw.append (he.symm ▸ hv)
      rw [continuation_tail,endpoint_append,he,score_append,Nat.cast_add,reward_succ,
        offset_succ,Int.cast_add,show Fin.tail (layers ω) = layers (Fin.tail ω) from rfl,
        show layers ω 0 = bits (ω 0) from rfl]
      have ed : ((u 0).dest x:ℝ) = x + ((u 0).dest 0:ℝ) := by
        rw [dest_zero (u 0) x,Int.cast_add]
      rw [ed] at hr
      linarith
    · refine ⟨0,Nat.zero_le _,[],?_,?_⟩
      · simp [collapse,slices,Path.nil]
      simpa [score,endpoint] using unpaid_step Λ p ω x u h


theorem cut_tilt (Λ : ℕ) (p : ℝ) {ω : Fin n → Slice} (hω : ∀ i, Consistent (ω i)) :
    ∃ i ≤ n, ∃ (x : ℤ) (k : ℕ), (point x k).arrived (collapse (part 0 i ω)) ∧
      tilt Λ (layers ω) 0 p ≤ (k:ℝ) + p*x + continuation Λ p i x ω := by
  obtain ⟨u,hu⟩ := tilt_attained Λ (layers ω) 0 p
  obtain ⟨i,hi,w,hw,h⟩ := cut_word Λ p hω (x := 0) (Finset.Subset.refl _) u
  refine ⟨i,hi,endpoint 0 w,score w,⟨window 0 n,w,hw,rfl,le_rfl⟩,?_⟩
  simpa [hu] using h

end
end KPZ.Penalty
