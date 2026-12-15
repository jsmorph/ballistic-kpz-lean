module

public import KPZ.Response.NestFrequency

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open KPZ.Response.Trials

variable {M : ℕ} {A : Fin M → Set Pair} {x : Input}

def regular (A : Fin M → Set Pair) (i : Fin M) :=
  {x : Input | law.real (Prod.mk x ⁻¹' A i) ≤ 1/8}

def busy (A : Fin M → Set Pair) :=
  {p | (M:ℝ)*(1/3200) < total A p}

theorem busy_measurable (ha : ∀ i, MeasurableSet (A i)) : MeasurableSet (busy A) :=
  measurableSet_lt measurable_const
    ((measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_total ha))

theorem frequent_regular (ha : ∀ i, MeasurableSet (A i))
    (h : law.real (Prod.mk x ⁻¹' busy A) ≤ 1/3200) :
    x ∈ Frequent 160 (regular A) := by
  let B := Prod.mk x ⁻¹' busy A
  let F (i : Fin M) := (Prod.mk x ⁻¹' A i).indicator (fun _ => (1:ℝ))
  have hm (i) := (ha i).preimage (measurable_prodMk_left (x := x))
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (F i) law :=
    (integrable_const _).indicator (hm i)
  have he (z : Input) : (∑ i, F i z) = (total A (x,z):ℝ) := by
    simp [F,Set.indicator,total,Finset.card_filter,-Finset.sum_boole]
  have hb : MeasurableSet B := (busy_measurable ha).preimage measurable_prodMk_left
  have hl (z : Input) :
      ∑ i, F i z ≤ (M:ℝ)*(1/3200) + B.indicator (fun _ => (M:ℝ)) z := by
    rw [he]
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      have hu : total A (x,z) ≤ M := (Finset.card_filter_le _ _).trans_eq (by simp)
      exact (Nat.cast_le.mpr hu).trans (le_add_of_nonneg_left (by positivity))
    rw [Set.indicator_of_notMem hz,add_zero]
    exact le_of_not_gt hz
  have hh := integral_mono (integrable_finsetSum Finset.univ hi)
    ((integrable_const _).add ((integrable_const _).indicator hb)) hl
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hb),integral_const,
    probReal_univ,one_smul,integral_indicator hb,setIntegral_const,smul_eq_mul,
    integral_finsetSum _ hi] at hh
  have hh' : (total (fun i => (regular A i)ᶜ) x:ℝ)*(1/8) ≤
      ∑ i, ∫ z, F i z ∂law := by
    simp only [total,Finset.card_filter,Nat.cast_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show (∫ z, F i z ∂law) = law.real (Prod.mk x ⁻¹' A i) by
      unfold F; rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul,mul_one]]
    split
    next hn =>
      rw [Nat.cast_one,one_mul]
      exact (lt_of_not_ge hn).le
    rw [Nat.cast_zero,zero_mul]
    exact measureReal_nonneg
  unfold B at hh
  have hh₁ : 160*(total (fun i => (regular A i)ᶜ) x:ℝ) ≤ M := by
    linarith only [hh'.trans hh,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) M),
      Nat.cast_nonneg (α := ℝ) M]
  change 160*total (fun i => (regular A i)ᶜ) x ≤ M
  exact_mod_cast hh₁

theorem regular_tail (ha : ∀ i, MeasurableSet (A i)) :
    law.real (Frequent 160 (regular A))ᶜ ≤ 3200*freshLaw.real (busy A) := by
  let f := fun x => law (Prod.mk x ⁻¹' busy A)
  have hm : Measurable f := measurable_measure_prodMk_left (busy_measurable ha)
  have he : (Frequent 160 (regular A))ᶜ ⊆ {x | ENNReal.ofReal (1/3200) ≤ f x} :=
    fun x hx => (ENNReal.ofReal_le_ofReal (lt_of_not_ge
      (fun h => hx (frequent_regular ha h))).le).trans ENNReal.ofReal_toReal_le
  have ht := mul_meas_ge_le_lintegral₀ (μ := law) hm.aemeasurable (ENNReal.ofReal (1/3200))
  change _ ≤ ∫⁻ x, law (Prod.mk x ⁻¹' busy A) ∂law at ht
  rw [← Measure.prod_apply (busy_measurable ha)] at ht
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/3200)] at hh
  apply (measureReal_mono he).trans
  unfold Measure.real freshLaw
  linarith only [hh]

theorem Rows.rare {l : Fin M → ℕ} {d : Shell.ComparisonData} {S : Set ℝ} {k : ℝ}
    {c : Center} {W : Fin M → Set Tile} {U : ℕ → Fin M → Set Pair}
    (h : Rows l d S k c W U) (hk : 0 < k) (hl : Function.Injective l) (D : ℕ) :
    law.real (Frequent 160 (regular (rejected U D)))ᶜ ≤
      6400 * exp ((D:ℝ)-k*M/6400) := by
  refine (regular_tail (h.measurable_rejected D)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.many hk hl D (1/3200)) (by norm_num : (0:ℝ) ≤ 3200)).trans_eq ?_
  rw [show k*(M*(1/3200)/2) = k*M/6400 by ring]
  ring

end Nest

end Coordinates

end Response

end
end KPZ
