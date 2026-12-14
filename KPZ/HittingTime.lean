module

public import KPZ.Arrival
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

variable (x : ℤ) (k : ℕ)

def hitProb (t : ℝ) := if 0 ≤ t then arrival x k t.toNNReal else 0

theorem hitProb_mono : Monotone (hitProb x k) := by
  intro s t hst
  unfold hitProb
  split
  next h =>
    rw [ite_eq_left (h.trans hst)]
    exact arrival_mono x k (Real.toNNReal_mono hst)
  split
  · exact measureReal_nonneg
  · exact le_rfl

theorem arrival_continuous : Continuous (fun t : ℝ => arrival x k t.toNNReal) :=
  (arrival_lipschitz x k).continuous.comp (by fun_prop : Continuous Real.toNNReal)

def hitCDF : StieltjesFunction ℝ where
  toFun := hitProb x k
  mono' := hitProb_mono x k
  right_continuous' t := by
    by_cases ht : 0 ≤ t
    · apply (arrival_continuous x k).continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact ite_eq_left (ht.trans hu)
      · exact ite_eq_left ht
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (lt_of_not_ge ht)] with u hu
      exact ite_eq_right (not_le.mpr hu)

theorem hitCDF_atBot : Tendsto (hitCDF x k) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  exact (show hitProb x k t = 0 from ite_eq_right (not_le.mpr ht)).symm

theorem hitCDF_atTop : Tendsto (hitCDF x k) atTop (𝓝 1) := by
  refine ((arrival_limit x k).comp tendsto_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (show hitProb x k t = _ from ite_eq_left ht).symm

theorem hitCDF_continuous {t : ℝ} (ht : 0 < t) : ContinuousAt (hitCDF x k) t := by
  apply (arrival_continuous x k).continuousAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  exact ite_eq_left hu.le

def hittingLaw : Measure ℝ := (hitCDF x k).measure

instance : IsProbabilityMeasure (hittingLaw x k) := by
  constructor
  rw [hittingLaw,StieltjesFunction.measure_univ _ (hitCDF_atBot x k) (hitCDF_atTop x k)]
  simp

theorem hitting_cdf (t : ℝ) :
    hittingLaw x k (Iic t) = ENNReal.ofReal (hitProb x k t) := by
  rw [hittingLaw,StieltjesFunction.measure_Iic _ (hitCDF_atBot x k),sub_zero]
  rfl

theorem hitting_by (t : ℝ≥0) :
    hittingLaw x k (Iic (t : ℝ)) = clocks t {ω | (point x k).arrived ω} := by
  simp only [hitting_cdf,hitProb,ite_eq_left t.coe_nonneg,Real.toNNReal_coe,arrival,
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem hitting_survival {t : ℝ} (ht : 0 ≤ t) :
    hittingLaw x k (Ioi t) = (point x k).tail t := by
  rw [← compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,hitting_cdf,hitProb,ite_eq_left ht,
    arrival,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (prob_compl_eq_one_sub (point x k).measurable_arrived).symm

theorem hitting_ge {t : ℝ} (ht : 0 < t) :
    hittingLaw x k (Ici t) = (point x k).tail t := by
  rw [← hitting_survival x k ht.le,hittingLaw,
    StieltjesFunction.measure_Ici _ (hitCDF_atTop x k),StieltjesFunction.measure_Ioi _ (hitCDF_atTop x k),
    (hitCDF_continuous x k ht).continuousWithinAt.leftLim_eq]

theorem hitting_nonneg : 0 ≤ᵐ[hittingLaw x k] (fun t : ℝ => t) := by
  have he : hittingLaw x k (Iio 0) = 0 := by
    rw [hittingLaw,StieltjesFunction.measure_Iio _ (hitCDF_atBot x k),sub_zero]
    have h : Function.leftLim (hitCDF x k) 0 = 0 := by
      apply tendsto_nhds_unique ((hitCDF x k).mono.tendsto_leftLim 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (show hitProb x k t = 0 from ite_eq_right (not_le.mpr ht)).symm
    rw [h,ENNReal.ofReal_zero]
  rw [Filter.EventuallyLE,ae_iff]
  simp only [Pi.zero_apply,not_le]
  exact he

theorem hitting_lintegral : ∫⁻ t, ENNReal.ofReal t ∂hittingLaw x k = ENNReal.ofReal (mu x k) := by
  rw [lintegral_eq_lintegral_meas_lt _ (hitting_nonneg x k) measurable_id.aemeasurable,
    mu,Target.meanTime,ENNReal.ofReal_toReal (point_reachable x k).finite]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact hitting_survival _ _ (le_of_lt ht)

theorem hitting_integrable : Integrable id (hittingLaw x k) := by
  refine ⟨measurable_id.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := hitting_lintegral x k
  have hh : (fun t : ℝ => ENNReal.ofReal ‖id t‖) =ᵐ[hittingLaw x k] ENNReal.ofReal := by
    filter_upwards [hitting_nonneg x k] with t ht
    rw [id_eq,Real.norm_of_nonneg ht]
  rw [lintegral_congr_ae hh,he]
  exact ENNReal.ofReal_lt_top

theorem hitting_mean : ∫ t, t ∂hittingLaw x k = mu x k := by
  rw [integral_eq_lintegral_of_nonneg_ae (hitting_nonneg x k) measurable_id.aestronglyMeasurable,
    hitting_lintegral,ENNReal.toReal_ofReal (mu_nonneg _ _)]

theorem hitting_early {u : ℝ} (hu : 0 < u) :
    hittingLaw x k (Iic (mu x k - u)) ≤ ENNReal.ofReal (exp (-(u^2) / (4*(mu x k + u)))) := by
  by_cases h : 0 ≤ mu x k - u
  · let t : ℝ≥0 := ⟨mu x k - u,h⟩
    change hittingLaw x k (Iic (t : ℝ)) ≤ _
    rw [hitting_by]
    exact (point_reachable x k).early_tail t hu
      (show mu x k - u + u ≤ mu x k from (sub_add_cancel _ _).le)
  rw [hitting_cdf,hitProb,ite_eq_right h,ENNReal.ofReal_zero]
  exact zero_le

theorem hitting_late {u : ℝ} (hu : 0 < u) :
    hittingLaw x k (Ici (mu x k + u)) ≤ ENNReal.ofReal (exp (-(u^2) / (4*(mu x k + u)))) := by
  have ht := add_pos_of_nonneg_of_pos (mu_nonneg x k) hu
  rw [hitting_ge x k ht]
  exact (point_reachable x k).late_tail _ hu (Real.coe_toNNReal _ ht.le).ge

theorem hitting_concentration {u : ℝ} (hu : 0 ≤ u) :
    (hittingLaw x k).real {t | u ≤ |t - mu x k|} ≤ 2 * exp (-(u^2) / (4*(mu x k + u))) := by
  rcases hu.eq_or_lt with h|h
  · rw [← h]
    simp
  have he : {t | u ≤ |t - mu x k|} = Iic (mu x k - u) ∪ Ici (mu x k + u) := by
    ext t
    simp only [Set.mem_ofPred_eq,le_abs,Set.mem_union,Set.mem_Iic,Set.mem_Ici]
    constructor <;> rintro (h|h) <;> [right; left; right; left] <;> linarith
  rw [he,two_mul]
  apply (measureReal_union_le _ _).trans
  exact add_le_add
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hitting_early x k h)).trans
      (ENNReal.toReal_ofReal (exp_pos _).le).le)
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hitting_late x k h)).trans
      (ENNReal.toReal_ofReal (exp_pos _).le).le)

end
end KPZ
