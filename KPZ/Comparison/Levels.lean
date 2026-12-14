module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section

abbrev Level (n : ℕ) := Fin (n+1)

variable {n : ℕ}

def weight : (n : ℕ) → Level n → ℝ
  | 0, _ => 0
  | n+1, i => Fin.cases (2^n) (weight n) i

@[simp] theorem weight_zero (n : ℕ) : weight (n+1) 0 = 2^n := by
  rw [weight,Fin.cases_zero]

@[simp] theorem weight_succ (j : Level n) : weight (n+1) j.succ = weight n j := by
  rw [weight,Fin.cases_succ]

theorem weight_le (i : Level n) : 0 ≤ weight n i ∧ weight n i ≤ 2^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [weight_zero,pow_succ]
      exact ⟨by positivity,by linarith [show (0:ℝ) ≤ 2^n by positivity]⟩
    | succ i =>
      rw [weight_succ,pow_succ]
      exact ⟨(ih i).1,by linarith [(ih i).2,(ih i).1]⟩

def level : (n : ℕ) → ℝ → Level n
  | 0, _ => 0
  | n+1, x => if x < 2^n then (level n x).succ else 0

theorem level_measurable (n : ℕ) : Measurable (level n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x : ℝ => if x < 2^n then (level n x).succ else (0 : Level (n+1)))
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ((Measurable.of_discrete (f := fun i : Level n => i.succ)).comp ih) measurable_const

theorem rounding {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2^n) :
    weight n (level n x) ≤ x ∧ x ≤ 2*weight n (level n x)+1 := by
  induction n with
  | zero => simpa [weight,hx] using hu
  | succ n ih =>
    rw [level]
    split
    next h => rw [weight_succ]; exact ih h.le
    next h =>
      rw [weight_zero]
      rw [pow_succ] at hu
      exact ⟨le_of_not_gt h,by linarith⟩

def raise (b : Bool) (i : Level n) : Level (n+1) := if b then 0 else i.succ

theorem weight_raise (b : Bool) (i : Level n) :
    weight (n+1) (raise b i) = if b then 2^n else weight n i := by
  cases b <;> simp [raise]

abbrev copies (ι : Type*) [Fintype ι] {α : Type*} [MeasurableSpace α] (μ : Measure α) :=
  Measure.pi (fun _ : ι => μ)

def addLayer {ι : Type*} (b : ι → Bool) (i : ι → Level n) (j : ι) :=
  raise (b j) (i j)

theorem split_site (μ : Measure (Level (n+1))) [IsProbabilityMeasure μ] :
    ∃ ρ : Measure Bool, IsProbabilityMeasure ρ ∧
      ∃ ν : Measure (Level n), IsProbabilityMeasure ν ∧
        MeasurePreserving (Function.uncurry raise) (ρ.prod ν) μ := by
  let mark (i : Level (n+1)) := decide (i = 0)
  let ρ := μ.map mark
  have hm : Measurable mark := Measurable.of_discrete
  have hρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    hm.aemeasurable).mpr inferInstance
  let S : Set (Level (n+1)) := {0}ᶜ
  have hS : MeasurableSet S := .of_discrete
  let pred : Level (n+1) → Level n := Fin.cases 0 id
  have hd : Measurable pred := Measurable.of_discrete
  have hl : ∃ ν : Measure (Level n), IsProbabilityMeasure ν ∧
      ∀ i, μ S * ν {i} = μ {i.succ} := by
    by_cases he : μ S = 0
    · refine ⟨Measure.dirac 0,inferInstance,fun i => ?_⟩
      rw [he,zero_mul]
      exact (measure_mono_null (by simp [S,Ne.symm (Fin.succ_ne_zero i)] : ({i.succ} : Set (Level (n+1))) ⊆ S) he).symm
    have hν : IsProbabilityMeasure (cond μ S) := by
      constructor
      rw [cond_apply hS,Set.inter_univ,ENNReal.inv_mul_cancel he (measure_ne_top μ _)]
    refine ⟨(cond μ S).map pred,(Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr hν,
      fun i => ?_⟩
    rw [Measure.map_apply hd (.of_discrete),mul_comm,cond_mul_eq_inter hS]
    congr 1
    ext j
    cases j using Fin.cases <;> simp [S,pred,Ne.symm (Fin.succ_ne_zero i)]
  obtain ⟨ν,hν,hv⟩ := hl
  have hr : Measurable (Function.uncurry (raise (n := n))) := Measurable.of_discrete
  refine ⟨ρ,hρ,ν,hν,hr,Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply hr (.of_discrete)]
  cases i using Fin.cases with
  | zero =>
    have he : Function.uncurry (raise (n := n)) ⁻¹' {0} =
        ({true} : Set Bool) ×ˢ Set.univ := by
      ext ⟨b,j⟩
      cases b <;> simp [Function.uncurry,raise]
    rw [he,Measure.prod_prod,measure_univ,mul_one]
    unfold ρ
    rw [Measure.map_apply hm (.of_discrete)]
    congr 1
    ext
    simp [mark]
  | succ i =>
    have he : Function.uncurry (raise (n := n)) ⁻¹' {i.succ} =
        ({false} : Set Bool) ×ˢ {i} := by
      ext ⟨b,j⟩
      cases b <;> simp [Function.uncurry,raise,Ne.symm (Fin.succ_ne_zero i)]
    have h : ρ {false} = μ S := by
      unfold ρ
      rw [Measure.map_apply hm (.of_discrete)]
      congr 1
      ext
      simp [mark,S]
    rw [he,Measure.prod_prod,h,hv]

end
end KPZ.Comparison
