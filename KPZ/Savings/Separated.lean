module

public import KPZ.Savings.Pairs
public import KPZ.Savings.ShortTour
public import KPZ.Junction.Extension

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

variable {z : Point} {L D : ℕ} {S : Finset Point} {f : Point → ℝ} {A : ℝ}

def offsets (D : ℕ) := (ball 0 D).erase 0

theorem mem_offsets {k : Point} : k ∈ offsets D ↔ k ≠ 0 ∧ distance 0 k ≤ D := by
  rw [offsets,Finset.mem_erase,mem_ball]

theorem difference_offset {x y : Point} (hne : x ≠ y) (hd : distance x y ≤ D) :
    y-x ∈ offsets D := by
  rw [mem_offsets]
  refine ⟨sub_ne_zero.mpr hne.symm,?_⟩
  simpa [distance] using hd

def isolated (D : ℕ) (f : Point → ℝ) (x : Point) :=
  ∀ k ∈ offsets D, f (x+k) < f x

open scoped Classical
def retained (D : ℕ) (f : Point → ℝ) (S : Finset Point) :=
  S.filter (isolated D f)

theorem mem_retained {x : Point} :
    x ∈ retained D f S ↔ x ∈ S ∧ isolated D f x := Finset.mem_filter

theorem retained_subset (D f S) : retained D f S ⊆ S := fun _ hx => (mem_retained.mp hx).1

theorem retained_apart (D f S) :
    (↑(retained D f S) : Set Point).Pairwise (fun x y => D < distance x y) := by
  intro x hx y hy hne
  by_contra! hd
  have h₁ := (mem_retained.mp hx).2 _ (difference_offset hne hd)
  have h₂ := (mem_retained.mp hy).2 _ (difference_offset hne.symm (by
    unfold distance at hd ⊢; omega))
  rw [add_sub_cancel] at h₁ h₂
  exact h₁.not_ge h₂.le

theorem tour_list_valid (h : Tour z L S) :
    ∃ w : List Point, w.toFinset = S ∧ Valid z L 1 w := by
  induction h with
  | empty => exact ⟨[],by simp,by simp [Valid,Lattice.cost]⟩
  | @cons x y n l R h hy hl ih =>
    obtain ⟨w,hw,hc,hn⟩ := ih
    refine ⟨y::w,by simp [hw],?_,?_⟩
    · rw [Lattice.cost]
      unfold distance
      unfold step at hl
      omega
    rw [← List.nodup_iff_count_le_one,List.nodup_cons]
    exact ⟨fun h => hy (hw ▸ List.mem_toFinset.mpr h),List.nodup_iff_count_le_one.mpr hn⟩

theorem sum_le_list (h : Tour z L S) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S, f x ≤ bestList z L 1 f := by
  obtain ⟨w,rfl,hw⟩ := tour_list_valid h
  rw [List.sum_toFinset _ (List.nodup_iff_count_le_one.mpr hw.2)]
  exact hw.le_bestList hf

theorem thin (h : Tour z L S) (hf : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (D : ℕ) :
    ∑ y ∈ S, Lattice.high A (f y) ≤ ∑ y ∈ retained D f S, f y +
      ∑ k ∈ offsets D, bestList z L 1 (fun y => Lattice.high A (min (f y) (f (y+k)))) := by
  classical
  let g (k y : Point) := Lattice.high A (min (f y) (f (y+k)))
  have hg (k y : Point) : 0 ≤ g k y := high_nonneg hA _
  have he (y : Point) (hy : y ∈ S) :
      Lattice.high A (f y) ≤ (if isolated D f y then f y else 0) + ∑ k ∈ offsets D, g k y := by
    split
    · apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun j _ => hg j y)
      unfold Lattice.high
      split <;> simp [hf]
    next hh =>
      unfold isolated at hh
      push Not at hh
      obtain ⟨k,hk,hle⟩ := hh
      rw [zero_add]
      exact (show Lattice.high A (f y) = g k y by unfold g; rw [min_eq_left hle]).le.trans
        (Finset.single_le_sum (fun j _ => hg j y) hk)
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_comm]
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => sum_le_list h (hg k))

end
end KPZ.Savings
