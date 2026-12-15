module

public import KPZ.Lattice.Resample

@[expose] public section

namespace KPZ.Resample

open MeasureTheory ProbabilityTheory
noncomputable section

variable {ι : Type*} [DecidableEq ι] {i : ι} {S : Finset ι} {f : (ι → ℝ) → ℝ} {B : ℝ}

def loss (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) := (f x - f (erase i x))^2

theorem loss_measurable (hf : Measurable f) (i : ι) : Measurable (loss f i) :=
  (hf.sub (hf.comp (measurable_erase i))).pow_const (2:ℕ)

theorem change_bound (hf : ∀ i x, f (erase i x) ≤ f x) (i : ι) (S : Finset ι)
    (w : Sample ι) :
    (f (pick ∅ w) - f (erase i (pick ∅ w))) *
      (f (pick S w) - f (pick (insert i S) w)) ≤
    (loss f i (pick ∅ w) + loss f i (pick S w))/2 := by
  have h := hf i (pick (insert i S) w)
  rw [erase_pick] at h
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left h (f (pick S w)))
    (sub_nonneg.mpr (hf i (pick ∅ w)))).trans
  unfold loss
  nlinarith only [sq_nonneg ((f (pick ∅ w) - f (erase i (pick ∅ w))) -
    (f (pick S w) - f (erase i (pick S w))))]

variable [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

theorem unchanged (hf : Measurable f) (hi : i ∉ S) :
    ∫ w, f (erase i (pick ∅ w)) * f (pick S w) ∂pairs μ =
      ∫ w, f (erase i (pick ∅ w)) * f (pick (insert i S) w) ∂pairs μ := by
  let g (w : Sample ι) := f (erase i (pick ∅ w)) * f (pick S w)
  have hg : Measurable g :=
    (hf.comp ((measurable_erase i).comp (pick_law μ ∅).measurable)).mul
      (hf.comp (pick_law μ S).measurable)
  have h := integral_map (swap_law μ i).aemeasurable hg.aestronglyMeasurable
  rw [(swap_law μ i).map_eq] at h
  simpa only [g,erase_swap,pick_swap hi] using h

omit [Fintype ι] [DecidableEq ι] in
theorem eval_memLp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    {g : Ω → (ι → ℝ)} (hg : Measurable g) : MemLp (fun w => f (g w)) 2 ν :=
  MemLp.of_bound (hf.comp hg).aestronglyMeasurable B
    (ae_of_all ν fun w => by rw [Real.norm_eq_abs]; exact hb _)

theorem loss_integrable (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (i : ι) :
    Integrable (loss f i) (Measure.pi μ) := by
  have h := (eval_memLp (ν := Measure.pi μ) hf hb measurable_id).sub
    (eval_memLp hf hb (measurable_erase i))
  unfold loss
  simp only [sq]
  exact h.integrable_mul h

theorem cross_step (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (h₀ : ∀ i x, f (erase i x) ≤ f x) (hi : i ∉ S) :
    cross μ f S - cross μ f (insert i S) ≤ ∫ x, loss f i x ∂Measure.pi μ := by
  let x := pick (X := ℝ) (∅ : Finset ι)
  let y := pick (X := ℝ) S
  let z := pick (X := ℝ) (insert i S)
  let g (w : Sample ι) := erase i (x w)
  have hx := eval_memLp (ν := pairs μ) hf hb (pick_law μ ∅).measurable
  have hy := eval_memLp (ν := pairs μ) hf hb (pick_law μ S).measurable
  have hz := eval_memLp (ν := pairs μ) hf hb (pick_law μ (insert i S)).measurable
  have hg := eval_memLp (ν := pairs μ) hf hb
    ((measurable_erase i).comp (pick_law μ ∅).measurable)
  have hl (T : Finset ι) : Integrable (fun w => loss f i (pick T w)) (pairs μ) :=
    (pick_law μ T).integrable_comp_of_integrable (loss_integrable μ hf hb i)
  calc
    _ = ∫ w, (f (x w) - f (g w)) * (f (y w) - f (z w)) ∂pairs μ := by
      have he (T : Finset ι) :
          (∫ w, (f (x w) - f (g w)) * f (pick T w) ∂pairs μ) =
            cross μ f T - ∫ w, f (g w) * f (pick T w) ∂pairs μ := by
        have ht := eval_memLp (ν := pairs μ) hf hb (pick_law μ T).measurable
        simp only [sub_mul,cross]
        exact integral_sub (hx.integrable_mul ht) (hg.integrable_mul ht)
      have hd : (∫ w, f (g w) * f (y w) ∂pairs μ) = ∫ w, f (g w) * f (z w) ∂pairs μ :=
        unchanged μ hf hi
      simp only [mul_sub]
      rw [integral_sub (f := fun w => (f (x w)-f (g w))*f (y w))
        (g := fun w => (f (x w)-f (g w))*f (z w)) ((hx.sub hg).integrable_mul hy)
        ((hx.sub hg).integrable_mul hz),he S,he (insert i S),hd]
      ring
    _ ≤ ∫ w, (loss f i (pick ∅ w) + loss f i (pick S w))/2 ∂pairs μ :=
      integral_mono ((hx.sub hg).integrable_mul (hy.sub hz))
        (((hl ∅).add (hl S)).div_const 2) (change_bound h₀ i S)
    _ = _ := by
      rw [integral_div,integral_add (hl ∅) (hl S),integral_pick μ _ (loss_measurable hf i),
        integral_pick μ _ (loss_measurable hf i)]
      ring


theorem variance_le_loss (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (h₀ : ∀ i x, f (erase i x) ≤ f x) :
    Var[f; Measure.pi μ] ≤ ∫ x, ∑ i, loss f i x ∂Measure.pi μ := by
  have h (T : Finset ι) :
      cross μ f ∅ - cross μ f T ≤ ∑ i ∈ T, ∫ x, loss f i x ∂Measure.pi μ := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi]
      linarith only [ih,cross_step μ hf hb h₀ hi]
  rw [integral_finsetSum _ (fun i _ => loss_integrable μ hf hb i)]
  rw [cross_gap μ hf (eval_memLp hf hb measurable_id)]
  exact h Finset.univ

theorem variance_by_deletion (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (h₀ : ∀ i x, f (erase i x) ≤ f x) {C : ℝ} (hc : ∀ x, ∑ i, loss f i x ≤ C) :
    Var[f; Measure.pi μ] ≤ C := by
  apply (variance_le_loss μ hf hb h₀).trans
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_finsetSum Finset.univ (fun i _ => loss_integrable μ hf hb i))
      (integrable_const C) hc

end
end KPZ.Resample
