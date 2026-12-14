module

public import KPZ.Entropy.Total

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice Entropy MeasureTheory ProbabilityTheory
noncomputable section

open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A B C M : ℝ} {s : Finset ι}

variable {D : ℝ} {f : ℝ → ℝ}

theorem Grid.transform (h : Grid μ Z B C M) (hf : Measurable f)
    (hb : ∀ x, 0 ≤ x → f x ∈ Set.Icc 0 D) (hle : ∀ x, 0 ≤ x → f x ≤ x) :
    Grid μ (fun y => f ∘ Z y) D C M := by
  have hm (y) := hf.comp (h.measurable y)
  refine ⟨hm,fun y ω => hb _ (h.bounded y ω).1,
    h.independent.comp (fun _ => f) (fun _ => hf),?_,h.positive,?_⟩
  · intro y u hu
    apply le_trans _ (h.tail y u hu)
    exact measureReal_mono (fun ω hω => le_trans hω (hle _ (h.bounded y ω).1))
  intro e z n
  apply le_trans _ (h.mean e z n)
  have hi := greedy_integrable (μ := μ) (Z := fun y => f ∘ Z (e y)) (fun y => hm (e y))
    (fun y ω => (hb _ (h.bounded (e y) ω).1).2) z n
  apply integral_mono hi (h.integrable e z n)
  exact fun ω => maximum_mono (Finset.Subset.refl _) (fun y _ =>
    hle _ (h.bounded (e y) ω).1) z n

def band (A D x : ℝ) := if A ≤ x ∧ x ≤ D then x else 0

theorem measurable_band (A D : ℝ) : Measurable (band A D) :=
  Measurable.ite (measurableSet_Icc (a := A) (b := D)) measurable_id measurable_const

theorem band_nonneg (hA : 0 ≤ A) (D x : ℝ) : 0 ≤ band A D x := by
  unfold band
  split
  next hx => exact hA.trans hx.1
  exact le_rfl

theorem band_high (hA : 0 < A) (D x : ℝ) :
    Lattice.high (A/2) (band A D x) = band A D x := by
  unfold band
  split
  next hx => exact ite_eq_left (lt_of_lt_of_le (by linarith only [hA]) hx.1)
  simp [Lattice.high]

theorem Grid.band (h : Grid μ Z B C M) (hA : 0 < A) (hD : 0 < D) :
    Grid μ (fun y => Savings.band A D ∘ Z y) D C M := by
  apply h.transform (measurable_band A D)
  · intro x _
    refine ⟨band_nonneg hA.le D x,?_⟩
    unfold Savings.band
    split
    next hx => exact hx.2
    exact hD.le
  intro x hx
  unfold Savings.band
  split <;> simp [hx]

end
end KPZ.Savings
