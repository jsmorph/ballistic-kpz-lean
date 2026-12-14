module

public import KPZ.GOE
public import KPZ.LawOfLargeNumbers
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

def fluctuation (u : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Slice) :=
  ((height 0 ω : ℝ) - speed * t) / u t

def cubeScale (t : ℝ≥0) := (t : ℝ) ^ (1/3 : ℝ)

def moment (ν : ProbabilityMeasure ℝ) (k : ℕ) :=
  ∫ x, x^k ∂(ν : Measure ℝ)

def heightVariance (t : ℝ≥0) :=
  variance (fun ω => (height 0 ω : ℝ)) (clocks t)

def lawVariance (ν : ProbabilityMeasure ℝ) := variance id (ν : Measure ℝ)

structure FlatLimit (u : ℝ≥0 → ℝ) (a : ℝ) (ν : ProbabilityMeasure ℝ) : Prop where
  distribution : TendstoInDistribution (fluctuation u) atTop (fun x => a*x)
    clocks (ν : Measure ℝ)
  finite : ∀ k : ℕ, Integrable (fun x : ℝ => x^k) (ν : Measure ℝ)
  moments : ∀ k : ℕ, Tendsto (fun t => ∫ ω, fluctuation u t ω ^ k ∂clocks t)
    atTop (𝓝 (a^k * moment ν k))

def FlatOnePointLaw : Prop :=
  0 < speed ∧ ∃ (a : ℝ) (ν : ProbabilityMeasure ℝ), 0 < a ∧ IsTracyWidomGOE ν ∧
    0 < lawVariance ν ∧ FlatLimit cubeScale a ν

theorem cubeScale_pos {t : ℝ≥0} (ht : 0 < t) : 0 < cubeScale t :=
  Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) _

theorem cubeScale_cube (t : ℝ≥0) : cubeScale t ^ 3 = (t : ℝ) := by
  unfold cubeScale
  rw [← Real.rpow_mul_natCast t.coe_nonneg]
  norm_num

theorem cubeScale_sq (t : ℝ≥0) : cubeScale t ^ 2 = (t : ℝ) ^ (2/3 : ℝ) := by
  unfold cubeScale
  rw [← Real.rpow_mul_natCast t.coe_nonneg]
  congr 1
  norm_num

@[fun_prop] theorem measurable_fluctuation (u : ℝ≥0 → ℝ) (t : ℝ≥0) :
    Measurable (fluctuation u t) := by
  unfold fluctuation
  fun_prop

theorem height_integrable (t : ℝ≥0) :
    Integrable (fun ω => (height 0 ω : ℝ)) (clocks t) := by
  simpa using height_pow_integrable t 0 1

theorem fluctuation_integrable (u : ℝ≥0 → ℝ) (t : ℝ≥0) (k : ℕ) :
    Integrable (fun ω => fluctuation u t ω ^ k) (clocks t) := by
  simp only [fluctuation,div_pow,sub_eq_add_neg,add_pow]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro i _
  exact ((height_pow_integrable t 0 i).mul_const _).mul_const _

variable {u : ℝ≥0 → ℝ} {a : ℝ} {ν : ProbabilityMeasure ℝ}

theorem FlatLimit.mean_expansion (h : FlatLimit u a ν) :
    Tendsto (fun t : ℝ≥0 => (mean t - speed*t) / u t) atTop (𝓝 (a * moment ν 1)) := by
  have hm := h.moments 1
  simp only [pow_one] at hm
  refine hm.congr fun t => ?_
  unfold fluctuation
  rw [integral_div, integral_sub (height_integrable t) (integrable_const _),mean_height,
    integral_const,probReal_univ,one_smul]

theorem fluctuation_variance (u : ℝ≥0 → ℝ) (t : ℝ≥0) :
    variance (fluctuation u t) (clocks t) = heightVariance t / u t ^ 2 := by
  have h := variance_sub_const (height_integrable t).aestronglyMeasurable (speed*t)
  unfold fluctuation
  simp only [div_eq_mul_inv, variance_mul_const, h, heightVariance,inv_pow]

theorem FlatLimit.variance_expansion (h : FlatLimit u a ν) :
    Tendsto (fun t => heightVariance t / u t ^ 2) atTop (𝓝 (a^2 * lawVariance ν)) := by
  have hν : MemLp id 2 (ν : Measure ℝ) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (h.finite 2)
  have hlim := (h.moments 2).sub ((h.moments 1).pow 2)
  have he : (a^2 * moment ν 2) - (a^1 * moment ν 1)^2 = a^2 * lawVariance ν := by
    rw [lawVariance, variance_eq_sub hν]
    simp [moment,mul_pow,mul_sub]
  rw [he] at hlim
  refine hlim.congr fun t => ?_
  have hf : MemLp (fluctuation u t) 2 (clocks t) :=
    (memLp_two_iff_integrable_sq (measurable_fluctuation u t).aestronglyMeasurable).mpr
      (fluctuation_integrable u t 2)
  rw [← fluctuation_variance,variance_eq_sub hf]
  simp

end
end KPZ
