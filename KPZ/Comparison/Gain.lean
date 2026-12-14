module

public import KPZ.Comparison.Routes
public import KPZ.Comparison.Flags

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory Penalty Real
noncomputable section

variable {S : Finset Point} {a b c : Corner} {z : Point} {n : ℕ}
  {ν : Measure (Level n)} {ρ : Measure Bool} {μ : Measure (Level (n+1))}

def field (x : S → Level n) (z : Point) :=
  if h : z ∈ S then weight n (x ⟨z,h⟩) else 0

def mean (ν : Measure (Level n)) (S : Finset Point) (a b : Corner) :=
  ∫ x, optimum a b (field x) ∂copies S ν

def gain (ν : Measure (Level n)) (a b : Corner) (v : S → Bool) :=
  ∫ x, optimum a b (field (addLayer v x)) ∂copies S ν

theorem field_mono (v : S → Bool) (x : S → Level n) (y : Point) :
    field x y ≤ field (addLayer v x) y := by
  unfold field
  split
  next h =>
    rw [addLayer,weight_raise]
    split
    · exact (weight_le _).2
    exact le_rfl
  exact le_rfl

theorem field_flag {v : S → Bool} (hv : flag v z = true) (x : S → Level n) :
    field (addLayer v x) z = 2^n := by
  unfold flag at hv
  split at hv
  next hz => rw [field,dite_eq_left hz,addLayer,weight_raise,hv,ite_eq_left rfl]
  contradiction

variable [IsProbabilityMeasure ν]

theorem mean_nonneg (ν : Measure (Level n)) (S : Finset Point) (a b : Corner) :
    0 ≤ mean ν S a b := integral_nonneg fun _ => optimum_nonneg _ _ _

theorem mean_add (hac : Before a c) (hcb : Before c b) :
    mean ν S a c + mean ν S c b ≤ mean ν S a b := by
  unfold mean
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun _ => optimum_add hac hcb _

theorem mean_le_gain (ν : Measure (Level n)) [IsProbabilityMeasure ν] (a b : Corner)
    (v : S → Bool) : mean ν S a b ≤ gain ν a b v :=
  integral_mono Integrable.of_finite Integrable.of_finite fun x =>
    optimum_mono fun y _ => field_mono v x y

theorem through_gain {v : S → Bool} (hz : Inside a b z) (hv : flag v z = true) :
    mean ν S a (embed z) + (2^n + mean ν S (embed z) b) ≤ gain ν a b v := by
  have h (x : S → Level n) : optimum a (embed z) (field x) +
      (2^n + optimum (embed z) b (field x)) ≤ optimum a b (field (addLayer v x)) := by
    apply le_trans _ (optimum_through hz _)
    rw [field_flag hv]
    exact add_le_add (optimum_mono fun y _ => field_mono v x y)
      (add_le_add le_rfl (optimum_mono fun y _ => field_mono v x y))
  have he := integral_mono (μ := copies S ν) Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul] at he
  exact he

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

theorem mean_layer (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ) (S a b) :
    mean μ S a b = ∫ v, gain ν a b v ∂copies S ρ :=
  layer_integral hm (fun x => optimum a b (field x))

theorem mean_step (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ) (S a b) :
    mean ν S a b ≤ mean μ S a b := by
  rw [mean_layer hm]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (μ := copies S ρ) Integrable.of_finite Integrable.of_finite
      (fun v => mean_le_gain ν a b v)

theorem mean_bonus (hm : MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ)
    {d : ℝ} {E : Set (S → Bool)} (he : 1/2 ≤ (copies S ρ).real E)
    (hd : d ≤ mean ν S a b) (hw : ∀ v ∈ E, d + 2^n ≤ gain ν a b v) :
    d + 2^n/2 ≤ mean μ S a b := by
  have h (v : S → Bool) : d + 2^n*E.indicator (1 : (S → Bool) → ℝ) v ≤ gain ν a b v := by
    by_cases hv : v ∈ E
    · simpa [hv] using hw v hv
    simpa [hv] using hd.trans (mean_le_gain ν a b v)
  have h' := integral_mono (μ := copies S ρ) Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_indicator_one (.of_discrete)] at h'
  rw [mean_layer hm]
  exact le_trans (add_le_add le_rfl (by rw [div_eq_mul_one_div]; gcongr)) h'

end
end KPZ.Comparison
