module

public import KPZ.Lattice.Resample

@[expose] public section

namespace KPZ.Entropy

open MeasureTheory Real Resample
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {C : ℝ} {g : Ω → ℝ}

structure Weight (g : Ω → ℝ) (C : ℝ) : Prop where
  meas : Measurable g
  lower : ∀ x, 1 ≤ g x
  upper : ∀ x, g x ≤ C

theorem Weight.pos (h : Weight g C) (x : Ω) : 0 < g x := zero_lt_one.trans_le (h.lower x)

theorem Weight.two (h : Weight g C) (ν : Measure Ω) [IsFiniteMeasure ν] :
    MemLp g 2 ν :=
  MemLp.of_bound h.meas.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (h.pos x)]
    exact h.upper x)

theorem Weight.int (h : Weight g C) (ν : Measure Ω) [IsFiniteMeasure ν] :
    Integrable g ν := (h.two ν).integrable (by norm_num)

theorem Weight.log_two (h : Weight g C) (ν : Measure Ω) [IsFiniteMeasure ν] :
    MemLp (fun x => log (g x)) 2 ν :=
  MemLp.of_bound h.meas.log.aestronglyMeasurable (log C) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (h.lower x))]
    exact log_le_log (h.pos x) (h.upper x))

theorem Weight.comp {X : Type*} [MeasurableSpace X] {f : X → Ω} (h : Weight g C)
    (hf : Measurable f) : Weight (fun x => g (f x)) C :=
  ⟨h.meas.comp hf, fun _ => h.lower _, fun _ => h.upper _⟩

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (μ : ι → Measure ℝ)
  [∀ i, IsProbabilityMeasure (μ i)] {f : (ι → ℝ) → ℝ}

def mix (S : Finset ι) (x y : ι → ℝ) (i : ι) := if i ∈ S then y i else x i

omit [Fintype ι] in
theorem measurable_mix (S : Finset ι) : Measurable (Function.uncurry (mix S)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · simp only [Function.uncurry,mix,hi,ite_true]
    exact (measurable_pi_apply i).comp measurable_snd
  simp only [Function.uncurry,mix,hi,ite_false]
  exact (measurable_pi_apply i).comp measurable_fst

def avg (f : (ι → ℝ) → ℝ) (S : Finset ι) (x : ι → ℝ) :=
  ∫ y, f (mix S x y) ∂Measure.pi μ

theorem Weight.avg (h : Weight f C) (S : Finset ι) : Weight (avg μ f S) C := by
  have hm : Measurable (Function.uncurry fun x y => f (mix S x y)) :=
    h.meas.comp (measurable_mix S)
  have hi (x : ι → ℝ) : Integrable (fun y => f (mix S x y)) (Measure.pi μ) :=
    (h.comp ((measurable_mix S).comp (measurable_const.prodMk measurable_id))).int _
  refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable, ?_, ?_⟩
  · intro x
    simpa only [Entropy.avg,integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (1 : ℝ)) (hi x) (fun _ => h.lower _)
  intro x
  simpa only [Entropy.avg,integral_const,probReal_univ,one_smul] using
    integral_mono (hi x) (integrable_const C) (fun _ => h.upper _)

theorem avg_empty (f : (ι → ℝ) → ℝ) : avg μ f ∅ = f := by
  funext x
  have e (y : ι → ℝ) : mix ∅ x y = x := by funext j; simp [mix]
  simp [avg,e]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem avg_univ (f : (ι → ℝ) → ℝ) :
    avg μ f Finset.univ = fun _ => ∫ x, f x ∂Measure.pi μ := by
  funext x
  have e (y : ι → ℝ) : mix Finset.univ x y = y := by funext j; simp [mix]
  simp only [avg,e]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem avg_erase (f : (ι → ℝ) → ℝ) (S : Finset ι) (i : ι) (x : ι → ℝ) :
    avg μ f (insert i S) (erase i x) = avg μ f (insert i S) x := by
  have e (y : ι → ℝ) : mix (insert i S) (erase i x) y = mix (insert i S) x y := by
    funext j
    by_cases hj : j = i <;> simp [mix,erase,hj]
  simp only [avg,e]

end
end KPZ.Entropy
