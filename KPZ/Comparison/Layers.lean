module

public import KPZ.Comparison.Levels

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory ProbabilityTheory Real
noncomputable section

inductive Layers : (n : ℕ) → ℝ → Measure (Level n) → Prop
  | zero (μ : Measure (Level 0)) [IsProbabilityMeasure μ] : Layers 0 0 μ
  | next {n : ℕ} {T : ℝ} {ν : Measure (Level n)} {ρ : Measure Bool} {s : ℝ}
      {μ : Measure (Level (n+1))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
      [IsProbabilityMeasure μ]
      (h : Layers n T ν) (hs : 0 ≤ s) (hp : s^3 = 8192*ρ.real {true}*((2:ℝ)^n)^2)
      (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ) :
      Layers (n+1) (T+s^2) μ

variable {n : ℕ} {T : ℝ}

theorem exists_layers (μ : Measure (Level n)) [IsProbabilityMeasure μ] :
    ∃ T, Layers n T μ := by
  induction n with
  | zero => exact ⟨0,.zero μ⟩
  | succ n ih =>
    obtain ⟨ρ,hρ,ν,hν,hm⟩ := split_site μ
    obtain ⟨T,hT⟩ := ih ν
    let a : ℝ := 8192*ρ.real {true}*((2:ℝ)^n)^2
    have ha : 0 ≤ a := by unfold a; positivity
    let s := a^(1/3:ℝ)
    have hs : 0 ≤ s := Real.rpow_nonneg ha _
    have hp : s^3 = a := by
      unfold s
      rw [← Real.rpow_mul_natCast ha,show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    exact ⟨_,.next hT hs hp hm⟩

theorem Layers.nonneg {μ : Measure (Level n)} (h : Layers n T μ) : 0 ≤ T := by
  induction h with
  | zero => exact le_rfl
  | next _ _ _ _ ih => exact add_nonneg ih (sq_nonneg _)

variable {ρ : Measure Bool} {ν : Measure (Level n)} {μ : Measure (Level (n+1))}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem layer_law (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ)
    (ι : Type*) [Fintype ι] :
    MeasurePreserving (Function.uncurry addLayer)
      ((copies ι ρ).prod (copies ι ν)) (copies ι μ) := by
  have h := measurePreserving_arrowProdEquivProdArrow Bool (Level n) ι
    (fun _ => ρ) (fun _ => ν)
  exact (measurePreserving_pi (fun _ : ι => ρ.prod ν) (fun _ => μ)
    (f := fun _ => Function.uncurry raise) (fun _ => hm)).comp (h.symm _)

theorem layer_integral {ι : Type*} [Fintype ι]
    (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ)
    (f : (ι → Level (n+1)) → ℝ) :
    ∫ x, f x ∂copies ι μ = ∫ b, ∫ y, f (addLayer b y) ∂copies ι ν ∂copies ι ρ := by
  have he := integral_map (layer_law hm ι).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [(layer_law hm ι).map_eq, integral_prod _ Integrable.of_finite] at he
  exact he

end
end KPZ.Comparison
