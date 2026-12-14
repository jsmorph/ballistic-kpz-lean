module

public import KPZ.Response.TailMoments
public import KPZ.Response.GaussianWalk
public import Mathlib.MeasureTheory.Measure.Stieltjes

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

def gumbelCDF : StieltjesFunction ℝ where
  toFun x := exp (-exp (-x))
  mono' _ _ h := exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (neg_le_neg h)))
  right_continuous' _ := by fun_prop

private theorem gumbel_bot : Tendsto gumbelCDF atBot (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

private theorem gumbel_top : Tendsto gumbelCDF atTop (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))).neg
  rw [neg_zero,exp_zero] at h
  exact h

def gumbel : Measure ℝ := gumbelCDF.measure

instance : IsProbabilityMeasure gumbel :=
  gumbelCDF.isProbabilityMeasure gumbel_bot gumbel_top

theorem gumbel_Iic (x : ℝ) :
    gumbel (Set.Iic x) = ENNReal.ofReal (exp (-exp (-x))) := by
  rw [gumbel,gumbelCDF.measure_Iic gumbel_bot,sub_zero]
  rfl

theorem gumbel_integrable : Integrable id gumbel := by
  suffices h : ∀ u : ℝ, 1 ≤ u → gumbel.real {x | u^(1:ℝ)*1 < |id x|} ≤ 12 / u^(1+2 : ℕ) by
    exact (norm_of_tail (p := 1) le_rfl (by norm_num) (by decide : 0 < 1)
      (by norm_num) (by norm_num) (by norm_num) measurable_id h).finite.integrable le_rfl
  intro u hu
  have hu' := zero_lt_one.trans_le hu
  have hs : {x : ℝ | u^(1:ℝ)*1 < |id x|} ⊆ Set.Iic (-u) ∪ Set.Ioi u := by
    intro x hx
    simp only [Set.mem_ofPred_eq,rpow_one,mul_one,id_eq,lt_abs] at hx
    exact hx.elim Or.inr fun h => Or.inl (by change x ≤ -u; linarith)
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  have h₁ : gumbel.real (Set.Iic (-u)) ≤ exp (-u) := by
    rw [measureReal_def,gumbel_Iic,ENNReal.toReal_ofReal (by positivity),neg_neg,exp_le_exp]
    linarith [add_one_le_exp u]
  have h₂ : gumbel.real (Set.Ioi u) ≤ exp (-u) := by
    rw [measureReal_def,gumbel,gumbelCDF.measure_Ioi gumbel_top]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    apply ENNReal.ofReal_le_ofReal
    change 1 - exp (-exp (-u)) ≤ exp (-u)
    linarith [add_one_le_exp (-exp (-u))]
  apply (add_le_add h₁ h₂).trans
  have he := pow_div_factorial_le_exp u hu'.le 3
  rw [exp_neg,← two_mul]
  norm_num [Nat.factorial] at he
  field_simp
  norm_num
  linarith

def shocks : Measure Heights := Measure.infinitePi fun _ : ℤ => gumbel

instance : IsProbabilityMeasure shocks := by unfold shocks; infer_instance

def softMax (τ : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) : ℝ :=
  τ * log (∑ i ∈ I, exp (f i / τ))

def perturbed (τ : ℝ) {I : Finset ℤ} (hI : I.Nonempty) (f : ℤ → ℝ) (x : Heights) : ℝ :=
  I.sup' hI fun i => f i + τ*x i

variable {τ : ℝ} {I : Finset ℤ}

theorem exp_softMax (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    exp (softMax τ I f / τ) = ∑ i ∈ I, exp (f i / τ) := by
  rw [softMax,mul_div_cancel_left₀ _ hτ.ne']
  exact exp_log (Finset.sum_pos (fun i _ => exp_pos _) hI)

@[fun_prop] theorem measurable_perturbed (τ : ℝ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    Measurable (perturbed τ hI f) := by
  have h := Finset.measurable_sup' hI (f := fun i (x : Heights) => f i + τ*x i)
    (fun _ _ => by fun_prop)
  convert h using 1
  funext x
  simp only [perturbed,Finset.sup'_apply]

private theorem perturbed_Iic (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) (x : ℝ) :
    shocks (perturbed τ hI f ⁻¹' Set.Iic x) =
      ENNReal.ofReal (exp (-exp ((softMax τ I f - x) / τ))) := by
  let t := fun i => Set.Iic ((x-f i)/τ)
  have hs : perturbed τ hI f ⁻¹' Set.Iic x = Set.pi I t := by
    ext y
    simp only [Set.mem_preimage,Set.mem_Iic,perturbed,Finset.sup'_le_iff,Set.mem_pi,
      Finset.mem_coe,t,le_div_iff₀ hτ]
    exact forall_congr' fun i => forall_congr' fun _ => by
      rw [mul_comm (y i),le_sub_iff_add_le']
  rw [hs,shocks,Measure.infinitePi_pi _ (fun i _ => measurableSet_Iic)]
  simp only [gumbel_Iic,← ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => (exp_pos _).le),← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib,sub_div,Real.exp_sub,exp_softMax hτ hI,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.exp_sub]
  congr 1
  ring

theorem perturbed_law (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    shocks.map (perturbed τ hI f) =
      gumbel.map (fun x => softMax τ I f + τ*x) := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_perturbed _ _ _) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic,perturbed_Iic hτ hI]
  have hs : (fun y => softMax τ I f + τ*y) ⁻¹' Set.Iic x =
      Set.Iic ((x-softMax τ I f)/τ) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_Iic,le_div_iff₀ hτ]
    rw [mul_comm y,le_sub_iff_add_le']
  rw [hs,gumbel_Iic,← neg_div,neg_sub]

theorem integral_perturbed (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    (∫ x, perturbed τ hI f x ∂shocks) =
      softMax τ I f + τ * ∫ t, t ∂gumbel := by
  have h : (∫ x, perturbed τ hI f x ∂shocks) =
      ∫ y, softMax τ I f + τ*y ∂gumbel := by
    change (∫ x, id (perturbed τ hI f x) ∂shocks) = _
    rw [← integral_map (measurable_perturbed τ hI f).aemeasurable
      (measurable_id.aestronglyMeasurable),perturbed_law hτ,
      integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
    rfl
  have hi : Integrable (fun y : ℝ => τ*y) gumbel := gumbel_integrable.const_mul _
  rw [h,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,integral_const_mul]

theorem integrable_perturbed (hτ : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    Integrable (perturbed τ hI f) shocks := by
  have h : Integrable id (shocks.map (perturbed τ hI f)) := by
    rw [perturbed_law hτ,integrable_map_measure measurable_id.aestronglyMeasurable
      (by fun_prop)]
    exact (integrable_const _).add (gumbel_integrable.const_mul _)
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_perturbed _ _ _).aemeasurable).mp h

end Response

end
end KPZ
