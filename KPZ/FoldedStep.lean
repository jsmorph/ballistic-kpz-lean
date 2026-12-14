module

public import KPZ.FoldedPayoff

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

theorem seed_suffix {ω η : Slice} (h : ∀ x, FiniteDepth (join (ω,η)) x) (x : ℤ) :
    seed x η ≤ seed x (join (ω,η)) := by
  exact ciSup_le fun B => (best_mono (List.sublist_append_right (ω B) (η B)) x).trans
    ((h x).le_seed B)

theorem seed_single {ω η : Slice} (hω : Consistent ω) (hη : Consistent η)
    (hd : ∀ x, FiniteDepth η x) (h : ∀ x, FiniteDepth (join (ω,η)) x)
    {B : Box} {x : ℤ} (hx : ω B = [x]) (a : Move) :
    a.reward + seed (a.dest x) η ≤ seed x (join (ω,η)) := by
  have hp : Path (ω B) x [a] := hx.symm ▸ Path.act a (.nil _)
  simpa only [endpoint,score,add_zero] using continue_path hp hω hη (hd _) (h x)

namespace Folded

variable {W : ℕ} [NeZero W] {D : ℕ} {d : State W} {X : Fin W → ℤ} {ω η : Slice}

theorem payoff_suffix (h : ∀ x, FiniteDepth (join (ω,η)) x) :
    payoff D d X η ≤ payoff D d X (join (ω,η)) := by
  apply payoff_le
  intro i hi
  exact (Nat.sub_le_sub_right (seed_suffix h (X i)) _).trans (le_payoff hi)

theorem payoff_step (hω : Consistent ω) (hη : Consistent η) (hd : ∀ x, FiniteDepth η x)
    (h : ∀ x, FiniteDepth (join (ω,η)) x) {B : Box} {i : Fin W} (hx : ω B = [X i]) :
    gain d i + payoff D (update D d i) (nextSite d X i) η ≤ payoff D d X (join (ω,η)) := by
  let m := payoff D d X (join (ω,η))
  have stay : 1 + seed (X i) η ≤ seed (X i) (join (ω,η)) :=
    seed_single hω hη hd h hx .stay
  have left : seed (X i - 1) η ≤ seed (X i) (join (ω,η)) := by
    simpa only [Move.reward,Move.dest,zero_add] using seed_single hω hη hd h hx .left
  have right : seed (X i + 1) η ≤ seed (X i) (join (ω,η)) := by
    simpa only [Move.reward,Move.dest,zero_add] using seed_single hω hη hd h hx .right
  have hl (j : Fin W) (hj : d j ≤ D) : seed (X j) (join (ω,η)) - d j ≤ m :=
    le_payoff hj
  have hg : gain d i ≤ m := by
    unfold gain
    split
    next he => have := hl i (by omega); omega
    exact Nat.zero_le _
  rw [Nat.add_comm,← Nat.le_sub_iff_add_le hg]
  apply payoff_le
  intro j hj
  have hm := seed_suffix h (X j)
  by_cases hi : D < d i
  · rw [update,ite_eq_left hi] at hj ⊢
    rw [nextSite,ite_eq_right (by omega),gain,ite_eq_right (by omega)]
    have := hl j hj
    omega
  have hi' := hl i (by omega)
  rw [update,ite_eq_right hi] at hj ⊢
  by_cases he : j = i
  · subst j
    simp only [nextSite,lt_self_iff_false,ite_false,ite_true] at hj ⊢
    unfold gain at *
    split at * <;> omega
  rw [ite_eq_right he] at hj ⊢
  by_cases hb : j = i+1 ∨ i = j+1
  · rw [ite_eq_left hb] at hj ⊢
    by_cases hlt : d i < d j
    · rw [nextSite,ite_eq_left hlt]
      split
      · omega
      next he' => rw [ite_eq_left (hb.resolve_left he')]; omega
    rw [nextSite,ite_eq_right hlt]
    have := hl j (by omega)
    omega
  rw [ite_eq_right hb] at hj ⊢
  simp only [nextSite,ite_eq_right (not_or.mp hb).1,ite_eq_right (not_or.mp hb).2,ite_self]
  have := hl j (by omega)
  omega

end Folded
end
end KPZ
