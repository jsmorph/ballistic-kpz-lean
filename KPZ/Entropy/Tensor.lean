module

public import KPZ.Entropy.Replacement

@[expose] public section

namespace KPZ.Entropy

open MeasureTheory Real Resample
noncomputable section

variable {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {C : ℝ}

def cost (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) :=
  f x * (log (f x) - log (f (erase i x))) - f x + f (erase i x)

theorem tangent {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    x * log a - x * log b ≤ x * (log x - log y) - x + y + (y / b * a - y) := by
  have hp : 0 < y / b * a := by positivity
  have h := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hp.ne' hx.ne',log_mul (by positivity) ha.ne', log_div hy.ne' hb.ne'] at h
  have ht := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne',one_mul] at ht
  linarith only [ht]

variable [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

def panel (f : (ι → ℝ) → ℝ) (S : Finset ι) :=
  ∫ x, f x * log (avg μ f S x) ∂Measure.pi μ

theorem cost_int (h : Weight f C) (i : ι) : Integrable (cost f i) (Measure.pi μ) := by
  have hi := h.comp (measurable_erase i)
  exact (((h.two _).integrable_mul ((h.log_two _).sub (hi.log_two _))).sub
    (h.int _)).add (hi.int _)

theorem panel_step (h : Weight f C) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    panel μ f S - panel μ f (insert i S) ≤ ∫ x, cost f i x ∂Measure.pi μ := by
  have hs (T : Finset ι) : Integrable (fun x => f x * log (avg μ f T x)) (Measure.pi μ) :=
    (h.two (Measure.pi μ)).integrable_mul ((h.avg μ T).log_two _)
  have ha : Integrable (fun x => ratio μ f S i x * avg μ f S x) (Measure.pi μ) :=
    (ratio_two μ h S i).integrable_mul ((h.avg μ S).two _)
  have hb := (h.comp (measurable_erase i)).int (Measure.pi μ)
  have hc := cost_int μ h i
  calc
    _ ≤ ∫ x, cost f i x + (ratio μ f S i x * avg μ f S x - f (erase i x)) ∂Measure.pi μ := by
      unfold panel
      rw [← integral_sub (hs S) (hs (insert i S))]
      exact integral_mono ((hs S).sub (hs (insert i S))) (hc.add (ha.sub hb))
        fun x => tangent (h.pos x) (h.pos (erase i x)) ((h.avg μ S).pos x)
          ((h.avg μ (insert i S)).pos x)
    _ = _ := by
      rw [integral_add (g := fun x => ratio μ f S i x * avg μ f S x - f (erase i x)) hc (ha.sub hb),integral_sub ha hb,ratio_avg μ h hi,sub_self,add_zero]

theorem tensor (h : Weight f C) :
    (∫ x, f x * log (f x) ∂Measure.pi μ) -
      (∫ x, f x ∂Measure.pi μ) * log (∫ x, f x ∂Measure.pi μ) ≤
      ∫ x, ∑ i, cost f i x ∂Measure.pi μ := by
  have hs (S : Finset ι) :
      panel μ f ∅ - panel μ f S ≤ ∑ i ∈ S, ∫ x, cost f i x ∂Measure.pi μ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      linarith only [ih,panel_step μ h hi]
  rw [integral_finsetSum _ (fun i _ => cost_int μ h i)]
  simpa only [panel,avg_empty,avg_univ,integral_mul_const] using hs Finset.univ

end
end KPZ.Entropy
