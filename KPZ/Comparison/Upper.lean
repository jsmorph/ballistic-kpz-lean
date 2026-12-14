module

public import KPZ.Comparison.LogBound
public import KPZ.Comparison.Copies

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory Real Penalty KPZ.Lattice
noncomputable section

variable {S R : Finset Point} {m L n : ℕ} {a T : ℝ} {ν : Measure (Level n)} {z : Point}

theorem partition_first (a : ℝ) {f : Point → ℝ} {y : Point} (hy : y ∈ S)
    (hf : 0 < f y) (m : ℕ) (z : Point) :
    f y - a*span z y + log (partition 1 a (activity 1 f) m (S.erase y) y) ≤
      log (partition 1 a (activity 1 f) (m+1) S z) := by
  let q (x : Point) := partition 1 a (activity 1 f) m (S.erase x) x
  have hq (x : Point) : 0 < q x := partition_pos (activity_nonneg _ _) _ _ _ _ _
  have he (x : Point) (_ : x ∈ S) : 0 ≤ kernel 1 a z x * activity 1 f x * q x :=
    mul_nonneg (mul_nonneg (kernel_pos _ _ _ _).le (activity_nonneg _ _ _)) (hq x).le
  have hx : activity 1 f y = exp (1+f y) := by simp [activity,hf]
  have hp : 0 < activity 1 f y := hx.symm ▸ exp_pos _
  rw [partition]
  apply le_trans _ (log_le_log (mul_pos (mul_pos (kernel_pos _ _ _ _) hp) (hq y))
    ((Finset.single_le_sum he hy).trans (le_add_of_nonneg_left zero_le_one)))
  rw [log_mul (mul_pos (kernel_pos _ _ _ _) hp).ne' (hq y).ne',
    log_mul (kernel_pos _ _ _ _).ne' hp.ne',kernel,hx,log_exp,log_exp,div_one]
  unfold q
  linarith

theorem tour_partition (h : Tour z L R) (hs : R ⊆ S) (hm : R.card ≤ m)
    (ha : 0 ≤ a) {f : Point → ℝ} (hf : ∀ y ∈ R, 0 < f y) :
    ∑ y ∈ R, f y ≤ a*L + log (partition 1 a (activity 1 f) m S z) := by
  induction h generalizing S m with
  | empty z L =>
    rw [Finset.sum_empty]
    exact add_nonneg (by positivity) (log_nonneg (partition_one (activity_nonneg _ _) _ _ _ _ _))
  | @cons x y L l R h hy hl ih =>
    rw [Finset.card_insert_of_notMem hy] at hm
    cases m with
    | zero => omega
    | succ m =>
      have h₁ := Finset.mem_insert_self y R
      have h₂ : R ⊆ S.erase y := by
        intro i hi
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hy hi,hs (Finset.mem_insert_of_mem hi)⟩
      have h₃ := ih h₂ (Nat.le_of_succ_le_succ hm)
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have ht : span x y + l ≤ (L:ℝ) := by
        apply (add_le_add (span_le_step x y) le_rfl).trans
        exact_mod_cast hl
      rw [Finset.sum_insert hy]
      linarith [partition_first a (hs h₁) (hf _ h₁) m x,mul_le_mul_of_nonneg_left ht ha]

theorem greedy_partition (ha : 0 ≤ a) (z : Point) (L : ℕ) (f : Point → ℝ) :
    greedy z L f ≤ a*L +
      log (partition 1 a (activity 1 f) (ball z L).card (ball z L) z) := by
  apply maximum_le
  intro R hr h
  let F := R.filter (fun y => 0 < f y)
  have hs : F ⊆ R := Finset.filter_subset _ _
  have hu : F ⊆ ball z L := hs.trans hr
  apply le_trans _ (tour_partition (h.subset hs) hu (Finset.card_le_card hu) ha
    (f := f) (fun y hy => (Finset.mem_filter.mp hy).2))
  exact Finset.sum_le_sum_of_subset_of_nonpos hs (fun y hy h' =>
    le_of_not_gt fun hg => h' (Finset.mem_filter.mpr ⟨hy,hg⟩))

theorem Layers.upper [IsProbabilityMeasure ν] (h : Layers n T ν) (ht : T ≤ 1)
    (z : Point) (L : ℕ) :
    ∫ x, greedy z L (field x) ∂copies (ball z L) ν ≤ (1+T)*L + (2^n-1) := by
  have he := integral_mono (μ := copies (ball z L) ν) Integrable.of_finite
    Integrable.of_finite (fun x => greedy_partition (add_nonneg zero_le_one h.nonneg) z L (field x))
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,probReal_univ,one_smul] at he
  exact he.trans (add_le_add le_rfl (h.partition_bound ht _ _ _))

end
end KPZ.Comparison
