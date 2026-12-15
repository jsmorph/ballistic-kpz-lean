module

public import KPZ.Response.HistoryAssociation
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

def rise (A f l : ℝ) := min f (l+A) - l

def hit {α : Type*} (E : Set α) : α → ℝ := E.indicator 1

theorem hit_bounds {α : Type} (E : Set α) : Test (hit E) := Test.indicator E

theorem hit_mean {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Set α}
    (hE : MeasurableSet E) : (∫ r, hit E r ∂μ) = μ.real E := integral_indicator_one hE

theorem rise_bounds {A f l : ℝ} (hA : 0 ≤ A) (h : l ≤ f) : rise A f l ∈ Set.Icc 0 A :=
  ⟨sub_nonneg.mpr (le_min h (le_add_of_nonneg_right hA)),
    sub_le_iff_le_add'.mpr (min_le_right _ _)⟩

structure Comparison (A : ℝ) (F L : History → ℝ) (E O : Set History) : Prop where
  scale : 0 < A
  nonneg : ∀ r, 0 ≤ L r
  lower : ∀ r, L r ≤ F r
  inc : Increasing F
  incLower : Increasing L
  incTest : Increasing (hit E)
  low : ∀ r ∈ O, F r ≤ L r + A/2
  force : ∀ r ∈ O, ∀ s ∈ E, L r + A ≤ F s

variable {A : ℝ} {F L : History → ℝ} {E O : Set History} {B : Box} {t : ℝ≥0}

def boosted (A : ℝ) (F L : History → ℝ) (E : Set History) (r : History) :=
  min (max (F r) (sInf (F '' E))) (L r + A)

theorem Comparison.integrable (h : Comparison A F L E O)
    (hi : Integrable L (historyLaw B t)) : Integrable (boosted A F L E) (historyLaw B t) := by
  apply (hi.add (integrable_const A)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with r
  have he := (h.nonneg r).trans (h.lower r)
  rw [boosted,Real.norm_of_nonneg (le_min (le_max_of_le_left he) (add_nonneg (h.nonneg r) h.scale.le))]
  exact min_le_right _ _

theorem Comparison.on_test (h : Comparison A F L E O) (r : History) :
    hit E r * boosted A F L E r = hit E r * L r + hit E r * rise A (F r) (L r) := by
  by_cases hr : r ∈ E
  · have hl : BddBelow (F '' E) := ⟨0,by
      rintro _ ⟨s,_,rfl⟩
      exact (h.nonneg s).trans (h.lower s)⟩
    rw [boosted,max_eq_left (csInf_le hl (Set.mem_image_of_mem F hr)),rise]
    ring
  · simp [hit,hr]

theorem Comparison.improvement (h : Comparison A F L E O) (he : E.Nonempty)
    (r : History) : L r + rise A (F r) (L r) + A/2 * hit O r ≤ boosted A F L E r := by
  by_cases hr : r ∈ O
  · have hs : L r + A ≤ sInf (F '' E) := by
      apply le_csInf (he.image F)
      rintro _ ⟨s,hS,rfl⟩
      exact h.force r hr s hS
    simp only [hit,Set.indicator_of_mem hr,Pi.one_apply,mul_one,boosted,
      min_eq_right (le_max_of_le_right hs),rise]
    linarith only [min_le_left (F r) (L r+A),h.low r hr]
  · simp only [hit,Set.indicator_of_notMem hr,mul_zero,add_zero,rise,add_sub_cancel,boosted]
    exact min_le_min (le_max_left _ _) le_rfl

/-- The score with an entire spatial region deleted is independent of the
test.  Subtracting its mean after applying Harris to the boosted score
gives the ramp covariance estimate in §23. -/
theorem Comparison.covariance (h : Comparison A F L E O)
    (hi : Integrable L (historyLaw B t)) (he : E.Nonempty)
    (hind : IndepFun (hit E) L (historyLaw B t)) :
    (historyLaw B t).real E * (A/2) * (historyLaw B t).real O ≤
      ∫ r, (hit E r - (historyLaw B t).real E) * rise A (F r) (L r) ∂historyLaw B t := by
  let μ := historyLaw B t
  let R (r : History) := rise A (F r) (L r)
  have hr : Integrable R μ := by
    apply Integrable.mono' (integrable_const A) Measurable.of_discrete.aestronglyMeasurable
    filter_upwards with r
    have hb := rise_bounds h.scale.le (h.lower r)
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hE := hit_bounds E
  have hO := hit_bounds O
  have h₁ := integral_mono ((hi.add hr).add ((hO.integrable μ).const_mul (A/2)))
    (h.integrable hi) (h.improvement he)
  simp only [Pi.add_apply] at h₁
  rw [integral_add (f := fun r => L r + R r) (hi.add hr) ((hO.integrable μ).const_mul _),
    integral_add hi hr,integral_const_mul,hit_mean MeasurableSet.of_discrete] at h₁
  have h₂ := Harris.positive_integrable hE h.incTest (h.integrable hi)
    (fun r => le_min (le_max_of_le_left ((h.nonneg r).trans (h.lower r)))
      (add_nonneg (h.nonneg r) h.scale.le))
    (fun _ _ hs => min_le_min (max_le_max (h.inc hs) le_rfl)
      (add_le_add_left (h.incLower hs) _))
  simp_rw [h.on_test] at h₂
  have hI := hind.integral_mul_eq_mul_integral
    (hE.integrable μ).aestronglyMeasurable hi.aestronglyMeasurable
  simp only [Pi.mul_apply] at hI
  rw [integral_add (hE.bounded_mul hi) (hE.bounded_mul hr),
    hI,hit_mean MeasurableSet.of_discrete] at h₂
  change μ.real E * (A/2) * μ.real O ≤ ∫ r, (hit E r - μ.real E) * R r ∂μ
  simp_rw [sub_mul]
  rw [integral_sub (hE.bounded_mul hr) (hr.const_mul _),integral_const_mul]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (measureReal_nonneg (μ := μ) (s := E))]

end Ramp

end Response

end
end KPZ
