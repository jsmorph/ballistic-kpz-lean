module

public import KPZ.Savings.Permutation

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

/-- A polygon from p comes within τ of each site in S.  The budgets are the
total variations of its two coordinates. -/
inductive Cover (f : Point → Corner) (τ : ℝ) : Corner → ℝ → ℝ → Finset Point → Prop
  | empty (p : Corner) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Cover f τ p a b ∅
  | visit {p q : Corner} {a b u v : ℝ} {S : Finset Point} {x : Point}
      (h : Cover f τ q u v S) (hx : x ∉ S) (hc : travel (f x) q ≤ τ)
      (ha : |q.1-p.1| + u ≤ a) (hb : |q.2-p.2| + v ≤ b) : Cover f τ p a b (insert x S)

variable {f g : Point → Corner} {τ : ℝ} {p q : Corner}
  {a b u v : ℝ} {S T : Finset Point} {x : Point}

theorem Cover.nonneg (h : Cover f τ p a b S) : 0 ≤ a ∧ 0 ≤ b := by
  induction h with
  | empty _ ha hb => exact ⟨ha,hb⟩
  | visit _ _ _ ha hb ih => exact
      ⟨(add_nonneg (abs_nonneg _) ih.1).trans ha,(add_nonneg (abs_nonneg _) ih.2).trans hb⟩

theorem Cover.change_start (h : Cover f τ q u v S)
    (ha : |q.1-p.1| + u ≤ a) (hb : |q.2-p.2| + v ≤ b) : Cover f τ p a b S := by
  cases h with
  | empty _ h₁ h₂ =>
    exact .empty p ((add_nonneg (abs_nonneg _) h₁).trans ha)
      ((add_nonneg (abs_nonneg _) h₂).trans hb)
  | @visit _ r _ _ _ _ _ _ h hx hc h₁ h₂ =>
    exact .visit h hx hc (by linarith [abs_sub_le r.1 q.1 p.1])
      (by linarith [abs_sub_le r.2 q.2 p.2])

theorem Cover.insert (h : Cover f τ q u v S) (hc : travel (f x) q ≤ τ)
    (ha : |q.1-p.1| + u ≤ a) (hb : |q.2-p.2| + v ≤ b) :
    Cover f τ p a b (insert x S) := by
  by_cases hx : x ∈ S
  · rw [Finset.insert_eq_of_mem hx]
    exact h.change_start ha hb
  exact .visit h hx hc ha hb

theorem Cover.image (h : Cover f τ p a b S) (ht : T ⊆ S) {k : Point → Point}
    (he : ∀ y ∈ T, g (k y) = f y) : Cover g τ p a b (T.image k) := by
  induction h generalizing T with
  | empty p ha hb =>
    rw [Finset.subset_empty.mp ht,Finset.image_empty]
    exact .empty p ha hb
  | @visit p q _ _ _ _ R y h hy hc ha hb ih =>
    by_cases hm : y ∈ T
    · have ht' : T.erase y ⊆ R := fun z hz =>
        (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hz).2)).resolve_left
          (Finset.mem_erase.mp hz).1
      have hv := ih ht' (fun z hz => he z (Finset.mem_erase.mp hz).2)
      rw [← he _ hm] at hc
      simpa only [← Finset.image_insert,Finset.insert_erase hm] using hv.insert hc ha hb
    have ht' : T ⊆ R := fun z hz => (Finset.mem_insert.mp (ht hz)).resolve_left
      (by rintro rfl; exact hm hz)
    exact (ih ht' he).change_start ha hb

theorem Cover.subset (h : Cover f τ p a b S) (ht : T ⊆ S) : Cover f τ p a b T := by
  simpa using h.image ht (k := id) (g := f) fun _ _ => rfl

theorem Cover.residue {c : Bool} {l : ℝ → ℝ} (h : Cover (coords c l) τ p a b S)
    {R : ℕ} (i : Junction.Class R) :
    Cover (chart i c l) τ p a b
      ((S.filter (fun y => Lattice.residue R y = i)).image (shrink R)) := by
  apply h.image (Finset.filter_subset _ _)
  intro y hy
  rw [chart,expand_shrink (Finset.mem_filter.mp hy).2]

end
end KPZ.Savings
