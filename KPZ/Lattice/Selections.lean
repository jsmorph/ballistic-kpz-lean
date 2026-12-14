module

public import KPZ.Lattice.Count
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory Penalty Real
open scoped Classical
noncomputable section

variable {Ω : Type*} {S T : Finset Point} {z : Point} {L k : ℕ} {E : Point → Set Ω}

def selected (S : Finset Point) (z : Point) (L k : ℕ) (E : Point → Set Ω) : Set Ω :=
  ⋃ T ∈ candidates S z L k, ⋂ y ∈ T, E y

def tally (S : Finset Point) (z : Point) (L : ℕ) (E : Point → Set Ω) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (L+1), (selected S z L (i+1) E).indicator 1 ω

theorem tally_nonneg (ω : Ω) : 0 ≤ tally S z L E ω :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω

theorem Tour.le_tally (h : Tour z L T) (ht : T ⊆ S) (E : Point → Set Ω) (ω : Ω) :
    ∑ y ∈ T, (E y).indicator (1 : Ω → ℝ) ω ≤ tally S z L E ω := by
  let U := T.filter (fun y => ω ∈ E y)
  have hs := Finset.filter_subset (fun y => ω ∈ E y) T
  have he (i : ℕ) (hi : i ∈ Finset.range U.card) : ω ∈ selected S z L (i+1) E := by
    obtain ⟨V,hv,hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    exact Set.mem_iUnion₂.mpr ⟨V,Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hv.trans (hs.trans ht),hc⟩,h.subset (hv.trans hs)⟩,
      Set.mem_iInter₂.mpr (fun y hy => (Finset.mem_filter.mp (hv hy)).2)⟩
  calc
    _ = (U.card : ℝ) := by simp [U,Set.indicator,Finset.sum_boole]
    _ = ∑ i ∈ Finset.range U.card, (selected S z L (i+1) E).indicator 1 ω := by
      rw [Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem (he i hi) (1 : Ω → ℝ))]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (h.subset hs).card)
      (fun _ _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_selected (hE : ∀ y ∈ S, MeasurableSet (E y)) :
    MeasurableSet (selected S z L k E) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun _ ht =>
    MeasurableSet.biInter (Finset.countable_toSet _) fun y hy =>
      hE y ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1 hy)

theorem measurable_tally (hE : ∀ y ∈ S, MeasurableSet (E y)) :
    Measurable (tally S z L E) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_one.indicator (measurable_selected hE)

variable [IsProbabilityMeasure μ] {p a : ℝ}

theorem integrable_tally (hE : ∀ y ∈ S, MeasurableSet (E y)) :
    Integrable (tally S z L E) μ :=
  integrable_finsetSum _ fun _ _ => (integrable_const (1:ℝ)).indicator (measurable_selected hE)

theorem integral_tally (hE : ∀ y ∈ S, MeasurableSet (E y)) :
    ∫ ω, tally S z L E ω ∂μ =
      ∑ i ∈ Finset.range (L+1), μ.real (selected S z L (i+1) E) := by
  unfold tally
  rw [integral_finsetSum _ (f := fun i => (selected S z L (i+1) E).indicator (1 : Ω → ℝ))
    (fun _ _ => (integrable_const (1:ℝ)).indicator (measurable_selected hE))]
  exact Finset.sum_congr rfl fun _ _ => integral_indicator_one (measurable_selected hE)

omit [IsProbabilityMeasure μ] in
theorem selected_bound (hp : 0 ≤ p) (ha : 0 < a) (hu : a ≤ 1)
    (hj : ∀ T ⊆ S, μ.real (⋂ y ∈ T, E y) ≤ p^T.card) (z : Point) (L k : ℕ) :
    μ.real (selected S z L k E) ≤ exp (a*L) * (p*(3/a)^2)^k := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ candidates S z L k, p^k := by
      apply Finset.sum_le_sum
      intro T ht
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
      exact (hj T hs).trans_eq (by rw [hc])
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_pow p,mul_comm (p^k),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (candidate_count ha hu _ _ _ _) (by positivity)

end
end KPZ.Lattice
