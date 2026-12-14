module

public import KPZ.Response.Mixed

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {I : Finset ℤ} {τ : ℝ}

theorem softMax_congr (τ : ℝ) {f g : ℤ → ℝ} (h : ∀ i ∈ I, f i = g i) :
    softMax τ I f = softMax τ I g := by
  unfold softMax
  rw [Finset.sum_congr rfl (fun i (hi : i ∈ I) => congrArg (fun x => exp (x/τ)) (h i hi))]

theorem softMax_add (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ) :
    softMax τ I (fun i => f i + c) = softMax τ I f + c := by
  rw [← div_left_inj₀ hτ.ne']
  apply Real.exp_injective
  rw [exp_softMax hτ hI,add_div,Real.exp_add,exp_softMax hτ hI,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [add_div,Real.exp_add]

theorem softMax_bound (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    I.sup' hI f ≤ softMax τ I f ∧ softMax τ I f ≤ I.sup' hI f + τ*log I.card := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  constructor
  · apply Finset.sup'_le
    intro i hi
    rw [← div_le_div_iff_of_pos_right hτ,← exp_le_exp,exp_softMax hτ hI]
    exact Finset.single_le_sum (f := fun j => exp (f j / τ)) (fun _ _ => (exp_pos _).le) hi
  · rw [← div_le_div_iff_of_pos_right hτ,← exp_le_exp,exp_softMax hτ hI,
      add_div,mul_div_cancel_left₀ _ hτ.ne',Real.exp_add,exp_log hc,mul_comm]
    simpa only [nsmul_eq_mul] using I.sum_le_card_nsmul (fun i => exp (f i/τ))
      (exp (I.sup' hI f / τ)) (fun i hi => exp_le_exp.mpr
        (div_le_div_of_nonneg_right (Finset.le_sup' _ hi) hτ.le))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

@[fun_prop] theorem measurable_softMax {F : ℤ → Ω → ℝ} (hF : ∀ i, Measurable (F i))
    (τ : ℝ) (I : Finset ℤ) :
    Measurable (fun x => softMax τ I (fun i => F i x)) := by
  unfold softMax
  fun_prop

theorem integrable_softMax {F : ℤ → Ω → ℝ} (hm : ∀ i, Measurable (F i))
    (hi : ∀ i, Integrable (F i) P) (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    Integrable (fun x => softMax τ I (fun i => F i x + f i)) P := by
  have h := pricedMax_integrable hi hI f
  exact integrable_of_le_of_le
    (measurable_softMax (F := fun i x => F i x + f i)
      (fun i => (hm i).add measurable_const) _ _).aestronglyMeasurable
    (ae_of_all _ fun x => (softMax_bound hτ hI _).1)
    (ae_of_all _ fun x => (softMax_bound hτ hI _).2)
    h (h.add (integrable_const _))

theorem integral_smoothPrice_bound {P : Measure Heights} [IsProbabilityMeasure P]
    (hi : ∀ i, Integrable (walk i) P) (hτ : 0 < τ) (hI : I.Nonempty)
    (z : ℤ → ℤ) (f : ℤ → ℝ) :
    |(∫ x, smoothPrice τ I z f x ∂P) - ∫ x, pricedMax (walk ∘ z) I hI f x ∂P|
      ≤ τ*log I.card := by
  have hs : Integrable (smoothPrice τ I z f) P :=
    integrable_softMax (F := walk ∘ z) (fun i => measurable_walk _) (fun i => hi _) hτ hI f
  rw [← integral_sub hs (pricedMax_integrable (F := walk ∘ z) (fun i => hi _) hI f)]
  apply abs_integral_bounded
  intro x
  obtain ⟨hl,hu⟩ := softMax_bound hτ hI (fun i => walk (z i) x + f i)
  simp only [smoothPrice,pricedMax,Function.comp_apply,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact sub_le_iff_le_add'.mpr hu

end Response

end
end KPZ
