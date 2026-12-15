module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace KPZ.Resample

open MeasureTheory ProbabilityTheory
noncomputable section

variable {ι : Type*} [DecidableEq ι] {i : ι} {S : Finset ι}

abbrev Draw (ι X : Type*) := ι → X × X

abbrev Sample (ι : Type*) := Draw ι ℝ

variable {X : Type*}

def pick (S : Finset ι) (w : Draw ι X) (i : ι) := if i ∈ S then (w i).2 else (w i).1

def swap (i : ι) (w : Draw ι X) (j : ι) := if j = i then (w j).swap else w j

def erase (i : ι) (x : ι → ℝ) := Function.update x i 0

theorem measurable_erase (i : ι) : Measurable (erase i) :=
  measurable_update'.comp (measurable_id.prodMk measurable_const)

theorem erase_swap (i : ι) (w : Sample ι) :
    erase i (pick ∅ (swap i w)) = erase i (pick ∅ w) := by
  funext j
  by_cases hj : j = i <;> simp [erase,pick,swap,hj]

theorem pick_swap (hi : i ∉ S) (w : Draw ι X) :
    pick S (swap i w) = pick (insert i S) w := by
  funext j
  by_cases hj : j = i <;> simp [pick,swap,hj,hi]

theorem erase_pick (S : Finset ι) (i : ι) (w : Sample ι) :
    erase i (pick (insert i S) w) = erase i (pick S w) := by
  funext j
  by_cases hj : j = i <;> simp [erase,pick,hj]

variable [MeasurableSpace X] [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

abbrev pairs := Measure.pi fun i => (μ i).prod (μ i)

theorem pick_law (S : Finset ι) :
    MeasurePreserving (pick S) (pairs μ) (Measure.pi μ) := by
  apply measurePreserving_pi _ _
    (f := fun i (x : X × X) => if i ∈ S then x.2 else x.1)
  intro i
  by_cases hi : i ∈ S
  · simp only [hi,ite_true]
    exact measurePreserving_snd
  simp only [hi,ite_false]
  exact measurePreserving_fst

theorem swap_law (i : ι) :
    MeasurePreserving (swap i) (pairs μ) (pairs μ) := by
  apply measurePreserving_pi _ _
    (f := fun j (x : X × X) => if j = i then x.swap else x)
  intro j
  by_cases hj : j = i
  · subst j
    simp only [ite_true]
    exact Measure.measurePreserving_swap
  simp only [hj,ite_false]
  exact MeasurePreserving.id _

theorem integral_pick (S : Finset ι) {f : (ι → X) → ℝ} (hf : Measurable f) :
    ∫ w, f (pick S w) ∂pairs μ = ∫ x, f x ∂Measure.pi μ := by
  rw [← integral_map (pick_law μ S).aemeasurable hf.aestronglyMeasurable,(pick_law μ S).map_eq]

def cross (f : (ι → X) → ℝ) (S : Finset ι) :=
  ∫ w, f (pick ∅ w) * f (pick S w) ∂pairs μ

theorem cross_empty {f : (ι → X) → ℝ} (hf : Measurable f) :
    cross μ f ∅ = ∫ x, (f^2) x ∂Measure.pi μ := by
  rw [cross,sq]
  exact integral_pick μ ∅ (f := fun x => f x * f x) (hf.mul hf)

theorem cross_univ (f : (ι → X) → ℝ) :
    cross μ f Finset.univ = (∫ x, f x ∂Measure.pi μ)^2 := by
  have h := (measurePreserving_arrowProdEquivProdArrow X X ι μ μ).integral_comp'
    (fun z => f z.1 * f z.2)
  rw [integral_prod_mul] at h
  have e₀ : pick (X := X) (∅ : Finset ι) = fun w j => (w j).1 := by funext w j; simp [pick]
  have e₁ : pick (X := X) (Finset.univ : Finset ι) = fun w j => (w j).2 := by funext w j; simp [pick]
  rw [cross,e₀,e₁,sq]
  exact h

theorem cross_gap {f : (ι → X) → ℝ} (hf : Measurable f) (h : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] = cross μ f ∅ - cross μ f Finset.univ := by
  rw [variance_eq_sub h,cross_empty μ hf,cross_univ]

end
end KPZ.Resample
