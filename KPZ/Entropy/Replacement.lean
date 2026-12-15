module

public import KPZ.Entropy.Average

@[expose] public section

namespace KPZ.Entropy

open MeasureTheory Real Resample
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (μ : ι → Measure ℝ)
  [∀ i, IsProbabilityMeasure (μ i)] {f : (ι → ℝ) → ℝ} {C : ℝ}

theorem weighted_avg (h : Weight f C) {g : (ι → ℝ) → ℝ}
    (hg : MemLp g 2 (Measure.pi μ)) (S : Finset ι) :
    (∫ w, g (pick ∅ w) * f (pick S w) ∂pairs μ) =
      ∫ x, g x * avg μ f S x ∂Measure.pi μ := by
  let F (z : (ι → ℝ) × (ι → ℝ)) := g z.1 * f (mix S z.1 z.2)
  have hi : Integrable F ((Measure.pi μ).prod (Measure.pi μ)) :=
    (hg.comp_measurePreserving measurePreserving_fst).integrable_mul
      ((h.comp (measurable_mix S)).two _)
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι μ μ).integral_comp' F
  rw [integral_prod F hi] at he
  have h₀ : pick (X := ℝ) (∅ : Finset ι) = fun w j => (w j).1 := by funext w j; simp [pick]
  rw [h₀]
  apply he.trans
  simp only [F,integral_const_mul,avg]

theorem insert_avg (h : Weight f C) {i : ι} {S : Finset ι} (hi : i ∉ S)
    {g : (ι → ℝ) → ℝ} (hm : Measurable g) (hg : MemLp g 2 (Measure.pi μ))
    (he : ∀ x, g (erase i x) = g x) :
    (∫ x, g x * avg μ f S x ∂Measure.pi μ) =
      ∫ x, g x * avg μ f (insert i S) x ∂Measure.pi μ := by
  let F (w : Sample ι) := g (pick ∅ w) * f (pick S w)
  have hf : Measurable F := (hm.comp (pick_law μ ∅).measurable).mul
    (h.meas.comp (pick_law μ S).measurable)
  have e (w : Sample ι) : g (pick ∅ (swap i w)) = g (pick ∅ w) := by
    rw [← he,erase_swap,he]
  have hs := integral_map (swap_law μ i).aemeasurable hf.aestronglyMeasurable
  rw [(swap_law μ i).map_eq] at hs
  rw [← weighted_avg μ h hg, ← weighted_avg μ h hg]
  simpa only [F,e,pick_swap hi] using hs

def ratio (f : (ι → ℝ) → ℝ) (S : Finset ι) (i : ι) (x : ι → ℝ) :=
  f (erase i x) / avg μ f (insert i S) x

theorem ratio_meas (h : Weight f C) (S : Finset ι) (i : ι) :
    Measurable (ratio μ f S i) :=
  (h.meas.comp (measurable_erase i)).div (h.avg μ _).meas

theorem ratio_two (h : Weight f C) (S : Finset ι) (i : ι) :
    MemLp (ratio μ f S i) 2 (Measure.pi μ) := by
  apply MemLp.of_bound (ratio_meas μ h S i).aestronglyMeasurable C
  filter_upwards with x
  have h₁ := h.avg μ (insert i S)
  rw [Real.norm_eq_abs,ratio,abs_of_pos (div_pos (h.pos _) (h₁.pos x))]
  exact (div_le_self (h.pos _).le (h₁.lower x)).trans (h.upper _)

theorem ratio_avg (h : Weight f C) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    (∫ x, ratio μ f S i x * avg μ f S x ∂Measure.pi μ) =
      ∫ x, f (erase i x) ∂Measure.pi μ := by
  have he (x) : ratio μ f S i (erase i x) = ratio μ f S i x := by
    have e : erase i (erase i x) = erase i x := by simp [erase]
    rw [ratio,ratio,e,avg_erase]
  rw [insert_avg μ h hi (ratio_meas μ h S i) (ratio_two μ h S i) he]
  exact integral_congr_ae (ae_of_all _ fun x =>
    div_mul_cancel₀ _ ((h.avg μ (insert i S)).pos x).ne')

end
end KPZ.Entropy
