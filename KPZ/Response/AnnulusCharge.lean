module

public import KPZ.Response.AnnulusWeight

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal

def charge (s : Finset Tile) (E : Tile → Set Input) (C : ℝ≥0∞) (x : ℤ) (y : Input) (a : ℝ) :=
  ∑ z ∈ s, if x = z.2 then
    (Set.Ico (z.1:ℝ) (z.1+1)).indicator (fun _ => (E z).indicator (fun _ => C) y) a
  else 0

variable {s : Finset Tile} {E : Tile → Set Input} {N : ℝ≥0} {x : ℤ} {y : Input} {a : ℝ}
    {e : Experiment} {C : ℝ≥0∞}

theorem charge_measurable (h : ∀ z, MeasurableSet (E z)) (s : Finset Tile)
    (C : ℝ≥0∞) (x : ℤ) : Measurable (Function.uncurry (charge s E C x)) := by
  refine Finset.measurable_fun_sum s fun z _ => ?_
  by_cases hx : x = z.2
  · simp only [hx,ite_true,Set.indicator_apply]
    exact Measurable.ite (measurableSet_Ico.preimage measurable_snd)
      (Measurable.ite ((h z).preimage measurable_fst) measurable_const measurable_const)
      measurable_const
  · simp [hx]

theorem le_charge (hs : (⌊a⌋,x) ∈ s) (he : y ∈ E (⌊a⌋,x)) (C : ℝ≥0∞) :
    C ≤ charge s E C x y a := by
  unfold charge
  apply le_trans _ (Finset.single_le_sum (fun _ _ => zero_le) hs)
  simp [he,Int.floor_le,Int.lt_floor_add_one]

theorem accumulated_charge (N : ℝ≥0) (s : Finset Tile) (E : Tile → Set Input)
    (C : ℝ≥0∞) (y : Input) :
    accumulated N (charge s E C) y ≤ Coarse.count s E y * C := by
  let f := fun z : Tile => (Set.Ico (z.1:ℝ) (z.1+1)).indicator
    (fun _ => (E z).indicator (fun _ => C) y)
  have ht (a : ℝ) : (∑' x, charge s E C x y a) = ∑ z ∈ s, f z a := by
    unfold charge
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp [f]
  unfold accumulated
  simp_rw [ht]
  apply (setLIntegral_le_lintegral _ _).trans
  rw [lintegral_finsetSum s (fun z _ => show Measurable (f z) from
    measurable_const.indicator measurableSet_Ico),
    show Coarse.count s E y * C = _ from Coarse.count_mul s E y (fun _ => C)]
  apply le_of_eq
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [f,lintegral_indicator measurableSet_Ico,Real.volume_Ico]

def residual (e : Experiment) (N : ℝ≥0) (s : Finset Tile)
    (E : Tile → Set Input) (C : ℝ≥0∞) (x : ℤ) (y : Input) (a : ℝ) :=
  weight e N x y a - charge s E C x y a

theorem residual_measurable (e : Experiment) (N : ℝ≥0) (s : Finset Tile)
    (h : ∀ z, MeasurableSet (E z)) (C : ℝ≥0∞) (x : ℤ) :
    Measurable (Function.uncurry (residual e N s E C x)) :=
  (weight_measurable e N x).sub (charge_measurable h s C x)

theorem totalWeight_le (h : ∀ z, MeasurableSet (E z)) (e : Experiment) (N : ℝ≥0)
    (s : Finset Tile) (C : ℝ≥0∞) (y : Input) :
    totalWeight e N y ≤
      accumulated N (residual e N s E C) y + Coarse.count s E y * C := by
  refine le_trans ?_ (add_le_add le_rfl (accumulated_charge N s E C y))
  unfold totalWeight accumulated
  rw [← lintegral_add_left (Measurable.tsum
    (fun x => (residual_measurable e N s h C x).of_uncurry_left))]
  refine lintegral_mono (fun a => ?_)
  rw [← tsum_add]
  exact tsum_le_tsum fun x => le_tsub_add

theorem square_sum {f g : Input → ℝ≥0∞} {u v : ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hu : (∫⁻ y, f y ^ 2 ∂law) ≤ u ^ 2) (hv : (∫⁻ y, g y ^ 2 ∂law) ≤ v ^ 2) :
    (∫⁻ y, (f y + g y)^2 ∂law) ≤ (u + v)^2 := by
  have h := ENNReal.lintegral_Lp_add_le (μ := law) hf.aemeasurable hg.aemeasurable
    (by norm_num : (1:ℝ) ≤ 2)
  simp only [ENNReal.rpow_two,Pi.add_apply] at h
  have h' := h.trans (add_le_add (ENNReal.rpow_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow hv (by norm_num : (0:ℝ) ≤ 1/2)))
  rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul] at h'
  norm_num at h'
  simpa [← ENNReal.rpow_mul_natCast] using ENNReal.pow_le_pow_left h' (n := 2)

theorem totalWeight_square (h : ∀ z, MeasurableSet (E z)) {u v : ℝ≥0∞}
    (hr : (∫⁻ y, accumulated N (residual e N s E C) y ^ 2 ∂law) ≤ u ^ 2)
    (hc : Coarse.moment s Set.univ E 2 ≤ v ^ 2) :
    (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ (u + v*C)^2 := by
  refine le_trans (lintegral_mono fun y => ENNReal.pow_le_pow_left
    (totalWeight_le h e N s C y)) ?_
  have hm := Coarse.measurable_count (s := s) (fun z _ => h z)
  refine square_sum (accumulated_measurable N (residual_measurable e N s h C))
    (hm.mul_const _) hr ?_
  simp_rw [mul_pow]
  rw [lintegral_mul_const _ (hm.pow_const _)]
  rw [Coarse.moment,Measure.restrict_univ] at hc
  exact mul_le_mul_left hc _

end Annulus

end Coordinates

end Response

end
end KPZ
