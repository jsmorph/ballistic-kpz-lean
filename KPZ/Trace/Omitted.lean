module

public import KPZ.Trace.Power
public import KPZ.Tests.Tails

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A r R : ℕ} {H δ M : ℝ}

def omittedMax (Z : Point → Ω → ℝ) (A r : ℕ) (H : ℝ)
    (z : Point) (L b : ℕ) (ω : Ω) :=
  bestList z L b (fun y => omitted A r H (Z y ω))

theorem Cutoff.omitted_max (h : Cutoff μ Z A H δ r) (ha : 0 < A) (hd : 0 < δ)
    (hz : ∀ y, Measurable (Z y)) (hi : RangeBound μ Z R) (z L b) :
    Integrable (omittedMax Z A r H z L b) μ ∧
    (∫ ω, omittedMax Z A r H z L b ω ∂μ) ≤
      24*b*(R+1)^2*(L+1)*mass δ A := by
  let Y := fun y => omitted A r H ∘ Z y
  have hY : RangeBound μ Y R := fun S hS =>
    (hi S hS).comp (fun _ => omitted A r H) (fun _ => measurable_omitted _ _ _)
  obtain ⟨hx,he⟩ := h.tail ha hd
  obtain ⟨hg,hb⟩ := hY.sparse (fun y => (measurable_omitted _ _ _).comp (hz y))
    (fun _ _ => omitted_nonneg _ _ _ _) hx z L b
  exact ⟨hg,hb.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

def tubeMax (Z : Point → Ω → ℝ) (H : ℝ) (S : Finset Point) (b : ℕ) (ω : Ω) :=
  b * ∑ y ∈ S, high H (Z y ω)

theorem tube_mean (ht : ∀ y, Tests.Tail μ (Z y) M) (hi : ∀ y, Integrable (Z y) μ)
    (hM : 0 ≤ M) (hH : 0 < H) (S : Finset Point) (b : ℕ) :
    Integrable (tubeMax Z H S b) μ ∧
    (∫ ω, tubeMax Z H S b ω ∂μ) ≤ b * (S.card * (2*M/H)) := by
  have hp (y) := (ht y).high (hi y) hM hH
  unfold tubeMax
  refine ⟨(integrable_finsetSum S (fun y _ => (hp y).1)).const_mul (b:ℝ),?_⟩
  rw [integral_const_mul,integral_finsetSum S (fun y _ => (hp y).1)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Finset.sum_le_card_nsmul _ _ _ (fun y _ => (hp y).2)).trans_eq (nsmul_eq_mul _ _)

theorem sum_tube {z : Point} {L b : ℕ} {w : List Point} {S : Finset Point}
    (hw : Valid z L b w) (hs : w.toFinset ⊆ S) (hH : 0 < H) (Y : Point → ℝ) :
    (w.map (fun y => high H (Y y))).sum ≤ b * ∑ y ∈ S, high H (Y y) := by
  rw [Finset.sum_list_map_count,Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ =>
    mul_nonneg (Nat.cast_nonneg b) (high_nonneg hH.le (Y y))))
  apply Finset.sum_le_sum
  intro y _
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw.2 y)) (high_nonneg hH.le _)

end
end KPZ.Trace
