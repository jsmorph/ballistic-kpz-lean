module

public import KPZ.Savings.Theorem
public import KPZ.Entropy.Maximum

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice Entropy MeasureTheory ProbabilityTheory
noncomputable section

open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A B C M : ℝ} {s : Finset ι}

def offers (Z : Point → Ω → ℝ) (e : ι → Point ≃ Point) (x : ι → Point) (n : ℕ)
    (j : ι) (ω : Ω) := greedy (x j) n (fun y => Z ((e j).symm y) ω)

theorem Grid.moment (h : Grid μ Z B C M) (hB : 0 < B) (e : Point ≃ Point)
    (x : Point) (n : ℕ) :
    Moment μ (fun ω => greedy x n (fun y => Z (e y) ω)) B := by
  have hi : iIndepFun (fun y => Z (e y)) μ := h.independent.precomp e.injective
  have hh : IndependentOn μ (fun y => Z (e y)) (ball x n) :=
    hi.precomp (g := fun y : ball x n => y.val) Subtype.val_injective
  exact hh.moment_maximum (fun _ _ => h.measurable _) hB (fun _ _ => h.bounded _) x n

theorem Grid.permutations (h : Grid μ Z B C M) (hB : 0 < B) (hs : s.Nonempty)
    (e : ι → Point ≃ Point) (x : ι → Point) (n : ℕ) :
    Integrable (s.sup' hs (offers Z e x n)) μ ∧
    (∫ ω, s.sup' hs (offers Z e x n) ω ∂μ) ≤
      (Real.exp 1 - 1) * (C * (n + 1)) + B * Real.log s.card := by
  have hi (j) (_ : j ∈ s) : Integrable (offers Z e x n j) μ :=
    h.integrable (e j).symm (x j) n
  exact ⟨integrable_sup hs hi,sign_bound hs hB hi
    (fun j _ => h.moment hB (e j).symm (x j) n)
    (fun j _ => h.mean (e j).symm (x j) n)⟩

def bestAllowance (Z : Point → Ω → ℝ) (D : ℕ) (A : ℝ) (z : Point) (L : ℕ)
    (hs : s.Nonempty) (e : ι → Point ≃ Point) (x : ι → Point) (n : ℕ) (ω : Ω) :=
  s.sup' hs (offers Z e x n) ω + collisions Z D A z L ω

theorem Grid.best_mean (h : Grid μ Z B C M) (hA : 0 < A) (hB : 0 < B) (D : ℕ)
    (z : Point) (L : ℕ) (hs : s.Nonempty) (e : ι → Point ≃ Point) (x : ι → Point) (n : ℕ) :
    Integrable (bestAllowance Z D A z L hs e x n) μ ∧
      (∫ ω, bestAllowance Z D A z L hs e x n ω ∂μ) ≤
        3*C*(n+1) + (collisionRate D M + 1)*(L+1)/A + B * Real.log s.card := by
  obtain ⟨hi,hu⟩ := collisions_mean h.independent h.measurable h.tail hA D z L
  obtain ⟨he,hv⟩ := h.permutations hB hs e x n
  refine ⟨he.add hi,?_⟩
  unfold bestAllowance
  rw [integral_add he hi]
  have hc := h.positive
  have h₁ := mul_le_mul_of_nonneg_right
    (show Real.exp 1 - 1 ≤ 3 by linarith only [Real.exp_one_lt_three])
    (show 0 ≤ C * (n+1:ℝ) by positivity)
  have h₂ : collisionRate D M*(L+1:ℝ)/A ≤ (collisionRate D M + 1)*(L+1:ℝ)/A := by
    gcongr
    linarith
  linarith only [hu,hv,h₁,h₂]

end
end KPZ.Savings
