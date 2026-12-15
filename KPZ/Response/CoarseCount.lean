module

public import KPZ.Response.AdditionIntegral

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open scoped ENNReal Classical

variable {ι : Type} {s : Finset ι} {E T : ι → Set Input} {U : Set Input}
    {j : ℕ} {D M C : ℝ≥0∞}

def points (s : Finset ι) (E : ι → Set Input) (y : Input) :=
  s.filter (fun i => y ∈ E i)

def count (s : Finset ι) (E : ι → Set Input) (y : Input) : ℝ≥0∞ :=
  (points s E y).card

theorem count_mul (s : Finset ι) (E : ι → Set Input) (y : Input) (g : Input → ℝ≥0∞) :
    count s E y * g y = ∑ i ∈ s, (E i).indicator g y := by
  simp only [count,points,Set.indicator_apply,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]

theorem measurable_count (h : ∀ i ∈ s, MeasurableSet (E i)) :
    Measurable (count s E) := by
  have he : count s E = fun y => ∑ i ∈ s, (E i).indicator (fun _ => (1:ℝ≥0∞)) y := by
    funext y
    simpa using count_mul s E y (fun _ => 1)
  rw [he]
  exact Finset.measurable_fun_sum s (fun i hi => measurable_const.indicator (h i hi))

theorem count_integral (h : ∀ i ∈ s, MeasurableSet (E i)) (U : Set Input)
    {g : Input → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in U, count s E y * g y ∂law) = ∑ i ∈ s, ∫⁻ y in U ∩ E i, g y ∂law := by
  simp_rw [count_mul s E _ g]
  rw [lintegral_finsetSum s (f := fun i => (E i).indicator g)
    (fun i hi => hg.indicator (h i hi))]
  exact Finset.sum_congr rfl fun i hi => by
    rw [lintegral_indicator (h i hi),Measure.restrict_restrict (h i hi),Set.inter_comm]

theorem count_pow (h : ∀ i ∈ s, MeasurableSet (E i)) (U : Set Input) (j : ℕ) :
    (∫⁻ y in U, count s E y ^ (j+1) ∂law) =
      ∑ i ∈ s, ∫⁻ y in U ∩ E i, count s E y ^ j ∂law := by
  simp_rw [pow_succ']
  exact count_integral h U ((measurable_count h).pow_const j)

theorem shift_pow (D z : ℝ≥0∞) (j : ℕ) : (D+z)^j ≤ (D+1)^j * (1+z^j) := by
  rcases le_total z 1 with h|h
  · exact (ENNReal.pow_le_pow_left (add_le_add le_rfl h)).trans
      (le_mul_of_one_le_right zero_le (le_add_of_nonneg_right zero_le))
  have he : D+z ≤ (D+1)*z := by
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right zero_le h) le_rfl
  exact (ENNReal.pow_le_pow_left he).trans (by
    rw [mul_pow]
    exact mul_le_mul_right (le_add_of_nonneg_left zero_le) _)

theorem count_step {F : ι → Set Input}
    (he : ∀ i ∈ s, MeasurableSet (E i)) (hf : ∀ i ∈ s, MeasurableSet (F i))
    (ht : ∀ i ∈ s, MeasurableSet (T i))
    (hp : ∀ᵐ y ∂law, count s F y ≤ D)
    (hc : ∀ i ∈ s, (∫⁻ y in U ∩ E i, count s E y ^ j ∂law) ≤
      C * ∫⁻ y in U ∩ F i, (D+count s T y)^j ∂law)
    (hm : (∫⁻ y in U, count s T y ^ j ∂law) ≤ M * law U) :
    (∫⁻ y in U, count s E y ^ (j+1) ∂law) ≤
      C * (D * (D+1)^j) * (1+M) * law U := by
  have hg : Measurable (fun y => (D + count s T y)^j) := ((measurable_const (a := D)).add (measurable_count ht)).pow_const j
  rw [count_pow he U j]
  apply (Finset.sum_le_sum hc).trans
  rw [← Finset.mul_sum,← count_integral hf U hg]
  calc
    _ ≤ C * ∫⁻ y in U, (D * (D+1)^j) * (1+count s T y ^ j) ∂law := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hp] with y hy
      rw [mul_assoc]
      exact mul_le_mul' hy (shift_pow _ _ _)
    _ ≤ _ := by
      rw [lintegral_const_mul (f := fun y => 1+count s T y ^ j) _ (measurable_const.add ((measurable_count ht).pow_const _)),
        lintegral_add_left measurable_const,lintegral_const,one_mul,Measure.restrict_apply_univ,
        mul_assoc C,mul_assoc C,mul_assoc (D * _),add_mul 1 M,one_mul]
      exact mul_le_mul_right (mul_le_mul_right (add_le_add le_rfl hm) _) _

end Coarse

end Coordinates

end Response

end
end KPZ
