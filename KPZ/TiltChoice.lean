module

public import KPZ.Tilt.Basic
public import KPZ.Depth

@[expose] public section

namespace KPZ

namespace Tilt

def optimum (r : History) (x : ℤ) : ℤ := evolve 1 id r.reverse x

theorem optimum_empty (x : ℤ) : optimum [] x = x := rfl

theorem optimum_ring (r : History) (x : ℤ) :
    optimum (x :: r) x = max (max (optimum r (x-1)) (optimum r x + 1)) (optimum r (x+1)) := by
  simp only [optimum,List.reverse_cons,evolve_last,deposit,ite_true]

theorem optimum_other (r : History) {x y : ℤ} (h : x ≠ y) :
    optimum (x :: r) y = optimum r y := by
  simp only [optimum,List.reverse_cons,evolve_last,deposit,ite_eq_right h]

theorem optimum_step (r : History) (x : ℤ) {y : ℤ} (h : |y-x| = 1) :
    optimum r y ≤ optimum (x :: r) x := by
  rw [optimum_ring]
  rw [← Int.natCast_natAbs] at h
  rcases (show y = x-1 ∨ y = x+1 by omega) with he|he <;> rw [he] <;> omega

theorem active_ne_zero {j : ℤ} (hj : j ∈ sites) : j ≠ 0 := by
  rintro rfl
  exact (by decide : (0 : ℤ) ∉ sites) hj

def Good (a : State) (r : History) (x : ℤ) : Prop :=
  ∀ j : ℤ, j ≠ 0 → -3 < a j → a j + optimum r (x+j) ≤ optimum r x

variable {a : State} {r : History} {x i : ℤ}

theorem initial_good (r : History) (x : ℤ) : Good initial r x :=
  fun _ _ h => (lt_irrefl _ h).elim

theorem good_emit {b : State} (h : ∀ j ∈ sites, -3 < b j →
    b j + optimum r (x+j) ≤ optimum r x) : Good (emit b) r x := by
  intro j _ hj
  unfold emit at hj ⊢
  split at hj
  next he =>
    rw [ite_eq_left he]
    have := h j he (by omega)
    omega
  omega

theorem Good.outside (p : Bound) (ha : p.valid a) {y : ℤ} (hne : y ≠ x)
    (ho : y-x ∉ sites) (h : Good a (y :: r) x) : Good a r x := by
  intro j hj hl
  have ne : y ≠ x+j := by
    intro he
    have he' : y-x = j := by omega
    rw [he'] at ho
    rw [p.outside a ha _ ho] at hl
    omega
  have hu := h j hj hl
  rwa [optimum_other r ne,optimum_other r hne] at hu

theorem Good.off (p : Bound) (ha : p.valid a) (hi : i ∈ sites)
    (h : Good a ((x+i) :: r) x) : ∃ u, off a i = some u ∧ Good u r x := by
  have hi₀ := active_ne_zero hi
  have he : x+i ≠ x := by omega
  have hu (j : ℤ) (hj : j ≠ 0) (hne : j ≠ i) (hl : -3 < a j) :
      a j + optimum r (x+j) ≤ optimum r x := by
    have hv := h j hj hl
    rwa [optimum_other r (by omega : x+i ≠ x+j),optimum_other r he] at hv
  rw [Tilt.off]
  split
  next hempty =>
    refine ⟨a,rfl,fun j hj hl => hu j hj ?_ hl⟩
    rintro rfl
    omega
  next hfull =>
    have ht := h i hi₀ (by have := (p.bounds a ha i).1; omega)
    rw [optimum_other r he] at ht
    have hn : ¬(|i| = 1 ∧ 0 < a i) := by
      rintro ⟨h₁,h₂⟩
      have hs := optimum_step r (x+i) (y := x) (by simpa using h₁)
      omega
    rw [ite_eq_right hn]
    refine ⟨_,rfl,good_emit ?_⟩
    intro j hj hl
    split at hl
    next heq =>
      subst j
      rw [ite_eq_left rfl]
      rw [optimum_ring] at ht
      omega
    next hne =>
      rw [ite_eq_right hne]
      have hv := hu j (active_ne_zero hj) hne
      split at hl
      next hadj =>
        rw [ite_eq_left hadj]
        have hs := optimum_step r (x+i) (y := x+j) (by rw [add_sub_add_left_eq_sub]; exact hadj)
        omega
      next hfar =>
        rw [ite_eq_right hfar]
        exact hv hl

theorem Good.stay (h : Good a (x :: r) x) (he : optimum (x :: r) x = optimum r x + 1) :
    Good (Tilt.stay a) r x := by
  apply good_emit
  intro j hj hl
  have hj₀ := active_ne_zero hj
  have hu (h' : -3 < a j) : a j + optimum r (x+j) ≤ optimum r x + 1 := by
    have hv := h j hj₀ h'
    rwa [optimum_other r (by omega : x ≠ x+j),he] at hv
  by_cases hs : |j| = 1
  · rw [ite_eq_left hs] at hl ⊢
    have hb := optimum_step r x (y := x+j) (by simpa using hs)
    omega
  rw [ite_eq_right hs] at hl ⊢
  omega

theorem Good.step (h : Good a (x :: r) x) {d : ℤ} (hd : |d| = 1)
    (he : optimum (x :: r) x = optimum r (x+d))
    (hs : optimum r x + 1 < optimum r (x+d))
    (ho : optimum r (x-d) + (if d < 0 then 1 else 0) ≤ optimum r (x+d)) :
    ∃ u, Tilt.step a d = some u ∧ Good u r (x+d) := by
  have hu (j : ℤ) (hj : j ≠ 0) (h' : -3 < a j) :
      a j + optimum r (x+j) ≤ optimum r (x+d) := by
    have hv := h j hj h'
    rwa [optimum_other r (by omega : x ≠ x+j),he] at hv
  have h₀ : d ≠ 0 := by rintro rfl; simp at hd
  have hn : ¬0 < a d := by
    intro hp
    have := hu d h₀ (by omega)
    omega
  rw [Tilt.step,ite_eq_right hn]
  refine ⟨_,rfl,good_emit ?_⟩
  intro j hj hl
  dsimp only at hl ⊢
  rw [show x+d+j=x+(j+d) by omega]
  split at hl
  next hz =>
    rw [ite_eq_left hz,hz,add_zero]
    omega
  next hz =>
    rw [ite_eq_right hz]
    have hv := hu (j+d) hz
    split at hl
    next he' =>
      rw [ite_eq_left he']
      rw [show x-d=x+(j+d) by omega] at ho
      omega
    next he' =>
      rw [ite_eq_right he']
      exact hv hl

theorem Good.choice (h : Good a (x :: r) x) :
    (optimum (x :: r) x = optimum r x + 1 ∧ Good (Tilt.stay a) r x) ∨
    (optimum (x :: r) x = optimum r (x+1) ∧ ∃ u, Tilt.step a 1 = some u ∧ Good u r (x+1)) ∨
    (optimum (x :: r) x = optimum r (x-1) ∧ ∃ u, Tilt.step a (-1) = some u ∧ Good u r (x-1)) := by
  have he := optimum_ring r x
  by_cases hs : optimum (x :: r) x = optimum r x + 1
  · exact Or.inl ⟨hs,h.stay hs⟩
  by_cases hr : optimum (x :: r) x = optimum r (x+1)
  · exact Or.inr (Or.inl ⟨hr,h.step (by decide) hr (by omega) (by simp; omega)⟩)
  right
  right
  rw [show x-1 = x+(-1) by omega] at he ⊢
  refine ⟨by omega,h.step (by decide) (by omega) (by omega) ?_⟩
  simp
  omega

end Tilt
end KPZ
