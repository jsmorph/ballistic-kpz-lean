module

public import KPZ.Road.Holes
public import KPZ.Road.Locations
public import KPZ.Vertical

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Real ProbabilityTheory Penalty
open scoped NNReal ENNReal
noncomputable section

variable {Λ n m : ℕ}

def itinerary (X : ℤ → ℤ) (j : ℤ) (m : ℕ) : Word m :=
  fun i => direction (X (j+i)) (X (j+i+1))

theorem itinerary_loc {X : ℤ → ℤ} (hx : ∀ k, |X (k+1) - X k| ≤ 1)
    (j : ℤ) {i : ℕ} (hi : i ≤ m) :
    X j + loc (itinerary X j m) i = X (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [loc_step _ hi,dest_zero,← add_assoc,ih (by omega)]
    simp only [itinerary,Nat.cast_succ,← add_assoc]
    rw [← dest_zero,direction_dest (hx _)]

def vacant (n m : ℕ) (j x : ℤ) (ω : Inputs) : Prop :=
  ∀ X : ℤ → ℤ, (∀ i, |X (i+1)-X i| ≤ 1) → (X j - x).natAbs ≤ n →
    m ≤ 2*((Finset.range m).filter fun i : ℕ => ω.1 (j+i) (X (j+i)) = false).card

theorem vacant_failure (hΛ : 3 ≤ Λ) (hn : 0 < n) (hm : n ≤ m) (j x : ℤ) :
    (inputs Λ).real {ω | ¬ vacant n m j x ω} ≤ 1/4 := by
  let P (y : ℤ) (u : Word m) (i : ℕ) : Point := (j+i,y+loc u i)
  have hi (y : ℤ) (u : Word m) : Function.Injective (P y u) := by
    intro i k h
    simpa [P] using congrArg Prod.fst h
  let bad (y : ℤ) := ⋃ u : Word m, tooFewVacant (P y u) m
  have hs : {ω | ¬ vacant n m j x ω} ⊆ ⋃ y ∈ KPZ.window x n, bad y := by
    intro ω hω
    by_contra hd
    apply hω
    intro X hX hy
    by_contra! hc
    apply hd
    let u := itinerary X j m
    refine Set.mem_iUnion.mpr ⟨X j,Set.mem_iUnion.mpr ⟨mem_window.mpr hy,
      Set.mem_iUnion.mpr ⟨u,?_⟩⟩⟩
    have he : ((Finset.range m).filter fun i => bit (P (X j) u i) ω = false) =
        ((Finset.range m).filter fun i : ℕ => ω.1 (j+i) (X (j+i)) = false) := by
      apply Finset.filter_congr
      intro i hi
      simp only [P,bit,u,itinerary_loc hX j (Finset.mem_range.mp hi).le]
    exact (show 2*((Finset.range m).filter fun i => bit (P (X j) u i) ω = false).card < m by
      rwa [he])
  have hb (y : ℤ) : (inputs Λ).real (bad y) ≤ (3:ℝ)^m * (2/100:ℝ)^m := by
    apply (measureReal_iUnion_fintype_le _).trans
    apply (Finset.sum_le_sum fun u _ => tooFewVacant_bound hΛ (hi y u) m).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    simp [Word,show Fintype.card Move = 3 by decide]
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum fun y _ => hb y).trans
  rw [Finset.sum_const,nsmul_eq_mul,window_card]
  have hn' : ((2*n+1:ℕ):ℝ) ≤ (3:ℝ)^m := by
    push_cast
    have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 2) m
    norm_num at h
    linarith [show (n:ℝ) ≤ m by exact_mod_cast hm]
  apply (mul_le_mul_of_nonneg_right hn' (by positivity)).trans
  rw [← mul_pow,← mul_pow]
  exact (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)).trans (by norm_num)

theorem vacant_probability (hΛ : 3 ≤ Λ) (hn : 0 < n) (j x : ℤ) :
    3/4 ≤ (inputs Λ).real {ω | vacant n (n*Λ^10) j x ω} := by
  have hf := vacant_failure hΛ hn (Nat.le_mul_of_pos_right n (pow_pos (by omega : 0 < Λ) 10)) j x
  have h := measureReal_union_le (μ := inputs Λ) {ω | vacant n (n*Λ^10) j x ω}
    {ω | ¬vacant n (n*Λ^10) j x ω}
  rw [show {ω | vacant n (n*Λ^10) j x ω} ∪ {ω | ¬vacant n (n*Λ^10) j x ω} = Set.univ
    from Set.union_compl_self _,probReal_univ] at h
  linarith

end
end KPZ.Road
