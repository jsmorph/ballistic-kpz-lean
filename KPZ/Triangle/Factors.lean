module

public import KPZ.Triangle.Contrast

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}
variable {t : Table (2*m)} {w : Strip m} {x : Row m}

def halfDensity (u : ℝ) (x : Row m) :=
  (fan u x).indicator (fun w => exp (-contrast w))

def fullDensity (u : ℝ) (n : ℕ) :=
  (pattern n u).indicator (fun t => exp (-alternating t))

theorem half_integrable (u : ℝ) (x : Row m) : Integrable (halfDensity u x) := by
  rw [halfDensity,integrable_indicator_iff (measurable_fan x u)]
  have hi : IntegrableOn (fun w : Strip m => exp (-contrast w)) (Icc 0 (fun _ => u)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  apply hi.mono_set
  intro w h
  exact ⟨fun p => (Fan.bound h p).1,fun p => (Fan.bound h p).2⟩

theorem full_integrable (u : ℝ) (n : ℕ) : Integrable (fullDensity u n) := by
  rw [fullDensity,integrable_indicator_iff (measurableSet_pattern n u)]
  have hi : IntegrableOn (fun t : Table n => exp (-alternating t)) (Icc 0 (fun _ => u)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  exact hi.mono_set (fun _ h => ⟨h.1.1,h.2⟩)

theorem half_zero (u : ℝ) (x : Row 0) : (∫ w, halfDensity u x w) = 1 := by
  have : IsEmpty (Side 0) := ⟨fun p => by have := p.2.2;omega⟩
  have hf : fan u x = univ := by
    ext w
    exact iff_of_true (show Fan u x w from ⟨by intros;omega,by intros;omega,by intros;omega⟩)
      (mem_univ _)
  simp only [halfDensity,hf,indicator_univ,contrast,Fintype.sum_empty,neg_zero,exp_zero,
    integral_const,Measure.real,volume_pi,Measure.pi_univ,Fintype.prod_empty,
    ENNReal.toReal_one,one_smul]

theorem full_factor (u : ℝ) (t : Table (2*m)) :
    fullDensity u (2*m) t =
      exp (∑ i, t (center i)) * halfDensity u (t ∘ center) (t ∘ upper) *
        halfDensity u (t ∘ center) (t ∘ lower) := by
  unfold fullDensity halfDensity
  by_cases h : t ∈ pattern (2*m) u
  · obtain ⟨h₁,h₂⟩ := pattern_iff.mp h
    rw [indicator_of_mem h,indicator_of_mem (show t ∘ upper ∈ fan u (t ∘ center) from h₁),
      indicator_of_mem (show t ∘ lower ∈ fan u (t ∘ center) from h₂),alternating_eq,
      ← exp_add,← exp_add]
    congr 1
    ring
  rw [indicator_of_notMem h]
  by_cases h₁ : t ∘ upper ∈ fan u (t ∘ center)
  · have h₂ : t ∘ lower ∉ fan u (t ∘ center) :=
      fun h₂ => h (pattern_iff.mpr ⟨h₁,h₂⟩)
    rw [indicator_of_notMem h₂,mul_zero]
  rw [indicator_of_notMem h₁,mul_zero,zero_mul]

theorem half_factor {x : Row (m+1)} (hx : x ∈ Ordered (m+1) u) (w : Strip (m+1)) :
    halfDensity u x w =
      (Same u x).indicator (fun y => (Short y).indicator (fun z =>
        exp (-∑ i, y i) * (exp (∑ i, z i) * halfDensity u z (w ∘ past)))
        (w ∘ second)) (w ∘ first) := by
  unfold halfDensity
  by_cases h₁ : w ∘ first ∈ Same u x
  · rw [indicator_of_mem h₁]
    by_cases h₂ : w ∘ second ∈ Short (w ∘ first)
    · rw [indicator_of_mem h₂]
      by_cases h₃ : w ∘ past ∈ fan u (w ∘ second)
      · have h : w ∈ fan u x := fan_iff.mpr ⟨hx,h₁,h₂,h₃⟩
        rw [indicator_of_mem h,indicator_of_mem h₃,contrast_eq,← exp_add,← exp_add]
        simp only [Function.comp_apply]
        congr 1
        ring
      have h : w ∉ fan u x := fun hw => h₃ (Fan.inner hw)
      rw [indicator_of_notMem h,indicator_of_notMem h₃,mul_zero,mul_zero]
    have h : w ∉ fan u x := fun hw => h₂ (Fan.short hw)
    rw [indicator_of_notMem h,indicator_of_notMem h₂]
  have h : w ∉ fan u x := fun hw => h₁ (Fan.same hw)
  rw [indicator_of_notMem h,indicator_of_notMem h₁]

end
end KPZ.Triangle
