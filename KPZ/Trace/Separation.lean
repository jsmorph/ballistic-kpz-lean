module

public import KPZ.Trace.Omitted
public import KPZ.Entropy.Signs

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A r R : ℕ} {H δ M : ℝ}

open Savings
variable {z : Point} {L b : ℕ} {w : List Point} {S : Finset Point}

theorem weight_split (A r : ℕ) (hH : 0 < H) (x : ℝ) :
    high A x ≤ high H x + omitted A r H x + band A (2*r) x := by
  unfold high omitted band
  have h := Nat.cast_nonneg (α := ℝ) A
  split_ifs <;> grind

omit [MeasurableSpace Ω] in
theorem list_split (hw : Valid z L b w) (hs : w.toFinset ⊆ S)
    (hH : 0 < H) (A r : ℕ) (ω : Ω) :
    (w.map (fun y => high A (Z y ω))).sum ≤
      tubeMax Z H S b ω + omittedMax Z A r H z L b ω +
      (w.map (fun y => band A (2*r) (Z y ω))).sum := by
  apply le_trans _ (add_le_add_left
    (add_le_add (sum_tube hw hs hH (fun y => Z y ω))
      (hw.le_bestList (fun _ => omitted_nonneg A r H (Z _ ω)))) _)
  clear hw hs
  induction w with
  | nil => simp
  | cons y w ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith only [ih,weight_split A r hH (Z y ω)]

theorem band_zero (A : ℕ) (x : ℝ) : band A (2*(↑(0:ℕ):ℝ)) x = 0 := by
  rw [Nat.cast_zero,mul_zero]
  unfold band
  split
  next hx => linarith [Nat.cast_nonneg (α := ℝ) A]
  exact rfl

def errorCost (Z : Point → Ω → ℝ) (A r : ℕ) (H : ℝ) (S : Finset Point)
    (z : Point) (L b : ℕ) (ω : Ω) :=
  tubeMax Z H S b ω + omittedMax Z A r H z L b ω

omit [MeasurableSpace Ω] in
theorem error_nonneg (hH : 0 < H) (ω : Ω) :
    0 ≤ errorCost Z A r H S z L b ω :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg
    fun _ _ => high_nonneg hH.le _)) (bestList_nonneg (fun _ => omitted_nonneg _ _ _ _) _ _ _)

theorem Cutoff.error_mean (h : Cutoff μ Z A H δ r) (ha : 0 < A) (hd : 0 < δ)
    (hz : ∀ y, Measurable (Z y)) (hi : RangeBound μ Z R) (ht : ∀ y, Tests.Tail μ (Z y) M)
    (hint : ∀ y, Integrable (Z y) μ) (hM : 0 ≤ M) (hH : 0 < H) (S : Finset Point) (z L b) :
    Integrable (errorCost Z A r H S z L b) μ ∧
    (∫ ω, errorCost Z A r H S z L b ω ∂μ) ≤
      b * (S.card * (2*M/H)) + 24*b*(R+1)^2*(L+1)*mass δ A := by
  obtain ⟨hi₁,he₁⟩ := tube_mean ht hint hM hH S b
  obtain ⟨hi₂,he₂⟩ := h.omitted_max ha hd hz hi z L b
  refine ⟨hi₁.add hi₂,?_⟩
  unfold errorCost
  rw [integral_add hi₁ hi₂]
  exact add_le_add he₁ he₂

end
end KPZ.Trace
