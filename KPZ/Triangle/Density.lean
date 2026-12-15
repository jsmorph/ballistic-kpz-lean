module

public import KPZ.Triangle.Path
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k n m r : ℕ} {u v a b : ℝ} {z : Environment}
variable {p q : Node n} {x y : Table n}

variable {ι : Type*} [Fintype ι]

def density (x : ι → ℝ) := ∏ i, exponentialPDFReal 1 (x i)

theorem density_nonneg (x : ι → ℝ) : 0 ≤ density x :=
  Finset.prod_nonneg fun _ _ => exponentialPDFReal_nonneg zero_lt_one _

theorem exp_integrable : Integrable (exponentialPDFReal 1) := by
  refine ⟨(measurable_exponentialPDFReal 1).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (exponentialPDFReal_nonneg zero_lt_one))]
  have hi : expMeasure 1 univ < ∞ := measure_lt_top _ _
  change (volume.withDensity (exponentialPDF 1)) univ < ∞ at hi
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hi
  exact hi

theorem density_integrable : Integrable (density (ι := ι)) :=
  Integrable.fintype_prod (f := fun _ : ι => exponentialPDFReal 1) (fun _ => exp_integrable)

theorem indicator_product (s : ι → Set ℝ) (x : ι → ℝ) :
    (univ.pi s).indicator density x = ∏ i, (s i).indicator (exponentialPDFReal 1) (x i) := by
  by_cases h : x ∈ univ.pi s
  · rw [indicator_of_mem h]
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (mem_univ_pi.mp h i) _).symm
  rw [indicator_of_notMem h]
  rw [mem_univ_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

theorem density_product (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι => expMeasure 1) =
      volume.withDensity (fun x => ENNReal.ofReal (density x)) := by
  apply Measure.pi_eq
  intro s hs
  have hS := MeasurableSet.univ_pi hs
  have ho : 0 ≤ᵐ[volume.restrict (univ.pi s)] density := Eventually.of_forall density_nonneg
  rw [withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal density_integrable.integrableOn ho,
    ← integral_indicator hS]
  simp_rw [indicator_product]
  rw [integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator (exponentialPDFReal 1)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
      (indicator_nonneg (fun _ _ => exponentialPDFReal_nonneg zero_lt_one _)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal exp_integrable.integrableOn
      (Eventually.of_forall (exponentialPDFReal_nonneg zero_lt_one))]
  exact (withDensity_apply (exponentialPDF 1) (hs i)).symm

theorem density_eq (x : ι → ℝ) :
    density x = (Ici 0).indicator (fun x : ι → ℝ => exp (-∑ i, x i)) x := by
  by_cases h : 0 ≤ x
  · rw [indicator_of_mem (show x ∈ Ici 0 from h),← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    simp [exponentialPDFReal,gammaPDFReal,show 0 ≤ x i from h i]
  rw [indicator_of_notMem (show x ∉ Ici 0 from h)]
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [exponentialPDFReal,gammaPDFReal,show ¬0 ≤ x i from hi]

theorem product_integral {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : ι => expMeasure 1).real A = ∫ x in Ici 0 ∩ A, exp (-∑ i, x i) := by
  have h₁ : MeasurableSet (Ici (0 : ι → ℝ)) := isClosed_Ici.measurableSet
  rw [Measure.real,density_product,withDensity_apply _ hA,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall density_nonneg)
      density_integrable.aestronglyMeasurable.restrict]
  simp_rw [density_eq]
  rw [integral_indicator h₁,Measure.restrict_restrict h₁]

end
end KPZ.Triangle
