module

public import KPZ.Inverse
public import KPZ.OnePoint
public import KPZ.Calibration.WeakMoments
public import KPZ.Calibration.Laplace

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

def BetaGrowth : Prop :=
  ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t →
    c * ((t : ℝ) / s) ^ η ≤ beta t / beta s

def normalizedPressure (z : ℝ) (n : ℝ≥0) : ℝ := n * pressure (z / beta n)

def slabLogMGF (z : ℝ) (T n : ℝ≥0) := log (centeredMGF (z / beta n) (T*n))

def scaledHeight (T n : ℝ≥0) (ω : Slice) :=
  ((height 0 ω : ℝ) - speed * (T*n : ℝ≥0)) / beta n

theorem beta_pos (n : ℝ≥0) : 0 < beta n := zero_lt_one.trans_le (beta_one_le n)

theorem normalizedPressure_mono {n : ℝ≥0} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    normalizedPressure x n ≤ normalizedPressure y n :=
  mul_le_mul_of_nonneg_left (pressure_mono (div_nonneg hx (beta_pos _).le)
    (div_nonneg (hx.trans hxy) (beta_pos _).le)
    (div_le_div_of_nonneg_right hxy (beta_pos _).le)) n.coe_nonneg

theorem normalizedPressure_le {n : ℝ≥0} (hn : 0 < n) :
    normalizedPressure 1 n ≤ 1 := by
  obtain ⟨hp,he⟩ := tilt_spec hn
  have hh : 1 / beta n ≤ tilt n := by
    have hu := one_div_le_one_div_of_le (one_div_pos.mpr hp) (le_max_right 1 (1 / tilt n))
    rwa [one_div_one_div] at hu
  apply le_trans (mul_le_mul_of_nonneg_left (pressure_mono (one_div_pos.mpr
    (beta_pos n)).le hp.le hh) n.coe_nonneg)
  rw [he,mul_div_cancel₀ _ (NNReal.coe_pos.mpr hn).ne']

def BoundedPressure (z : ℝ) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, normalizedPressure z n ≤ C

theorem bounded_pressure_one : BoundedPressure 1 :=
  ⟨1,(eventually_gt_atTop 0).mono fun _ ht => normalizedPressure_le ht⟩

theorem BetaGrowth.tendsto (h : BetaGrowth) : Tendsto beta atTop atTop := by
  obtain ⟨c,η,hc,hη,h⟩ := h
  have ht := ((tendsto_rpow_atTop hη).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hr := h 1 n le_rfl hn
  rw [NNReal.coe_one,div_one] at hr
  exact hr.trans (div_le_self (beta_pos n).le (beta_one_le 1))

theorem BetaGrowth.normalized (h : BetaGrowth) :
    ∀ᶠ n in atTop, normalizedPressure 1 n = 1 := by
  filter_upwards [h.tendsto.eventually (eventually_gt_atTop 1),eventually_gt_atTop 0] with n hn hp
  have he : beta n = 1 / tilt n := by
    rw [beta,max_eq_right]
    exact (lt_of_not_ge fun hle => hn.not_ge (max_le le_rfl hle)).le
  rw [normalizedPressure,he,one_div_one_div,(tilt_spec hp).2,
    mul_div_cancel₀ _ (NNReal.coe_pos.mpr hp).ne']

theorem BetaGrowth.bounded_pressure (h : BetaGrowth) {z : ℝ} (hz : 0 ≤ z) :
    ∃ C : ℝ, ∀ᶠ n in atTop, normalizedPressure z n ≤ C := by
  have hnorm := h.normalized
  obtain ⟨c,η,hc,hη,hg⟩ := h
  have hb := ((tendsto_rpow_atTop hη).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).const_mul_atTop hc
  obtain ⟨B,hB,hzB⟩ := ((eventually_ge_atTop (1 : ℝ≥0)).and
    (hb.eventually (eventually_ge_atTop z))).exists
  change z ≤ c * (B : ℝ)^η at hzB
  have hp : 0 < B := zero_lt_one.trans_le hB
  refine ⟨B,?_⟩
  have hdiv : Tendsto (fun n : ℝ≥0 => n/B) atTop atTop := tendsto_id.atTop_div_const hp
  filter_upwards [hdiv.eventually hnorm,hdiv.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with n h1 h2 hn
  have hratio := hg (n/B) n h2 (div_le_self hn.le hB)
  rw [NNReal.coe_div,div_div_cancel₀ (NNReal.coe_pos.mpr hn).ne'] at hratio
  have hz' : z / beta n ≤ 1 / beta (n/B) := by
    rw [div_le_div_iff₀ (beta_pos _) (beta_pos _),one_mul]
    exact (le_div_iff₀ (beta_pos _)).mp (hzB.trans hratio)
  unfold normalizedPressure
  apply le_trans (mul_le_mul_of_nonneg_left
    (pressure_mono (div_nonneg hz (beta_pos _).le) (div_nonneg zero_le_one (beta_pos _).le) hz')
    n.coe_nonneg)
  unfold normalizedPressure at h1
  rw [NNReal.coe_div,div_mul_eq_mul_div,div_eq_iff (NNReal.coe_pos.mpr hp).ne',one_mul] at h1
  exact h1.le

theorem slabLogMGF_le {z : ℝ} {T n : ℝ≥0} (hz : 0 ≤ z) (hT : 0 < T) (hn : 0 < n) :
    slabLogMGF z T n ≤ T * normalizedPressure z n := by
  have hu := (div_le_iff₀ (NNReal.coe_pos.mpr (mul_pos hT hn))).mp
    (pressure_bound (div_nonneg hz (beta_pos n).le) (mul_pos hT hn))
  rw [NNReal.coe_mul] at hu
  exact hu.trans_eq (by unfold normalizedPressure; ring)

theorem scaledHeight_exp (z : ℝ) (T n : ℝ≥0) :
    (∫ ω, exp (z * scaledHeight T n ω) ∂clocks (T*n)) = centeredMGF (z/beta n) (T*n) := by
  unfold scaledHeight centeredMGF
  rw [height_reversal]
  simp only [Function.comp_apply,div_mul_eq_mul_div,mul_div_assoc]
  exact integral_preserving (reverse_clocks _)
    (f := fun ω => exp (z * (((seed 0 ω : ℝ) - speed * (T*n : ℝ≥0)) / beta n))) (by fun_prop)

theorem scaledHeight_exp_integrable {z : ℝ} (hz : 0 ≤ z) (T n : ℝ≥0) :
    Integrable (fun ω => exp (z * scaledHeight T n ω)) (clocks (T*n)) := by
  have hi := (reverse_clocks (T*n)).integrable_comp_of_integrable
    (seed_exp_integrable (T*n) 0 (div_nonneg hz (beta_pos n).le))
  unfold scaledHeight
  rw [height_reversal]
  simp only [← mul_div_assoc,← div_mul_eq_mul_div]
  simp only [mul_sub,exp_sub]
  exact hi.div_const _

theorem scaledHeight_second_of_bounded {z : ℝ} (hz : 0 ≤ z) (h : BoundedPressure (2*z))
    {T : ℝ≥0} (hT : 0 < T) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω => exp (z * scaledHeight T n ω)^2) (clocks (T*n)) ∧
      (∫ ω, exp (z * scaledHeight T n ω)^2 ∂clocks (T*n)) ≤ C := by
  obtain ⟨B,hB⟩ := h
  refine ⟨exp (T*B),?_⟩
  filter_upwards [hB,eventually_gt_atTop 0] with n hb hn
  simp only [sq,← exp_add,← two_mul,← mul_assoc]
  refine ⟨scaledHeight_exp_integrable (by positivity) _ _,?_⟩
  rw [scaledHeight_exp]
  apply le_trans (centeredMGF_le (div_nonneg (by positivity) (beta_pos n).le) (mul_pos hT hn))
  apply exp_monotone
  rw [NNReal.coe_mul,mul_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb T.coe_nonneg

theorem BetaGrowth.scaledHeight_second (h : BetaGrowth) {z : ℝ} (hz : 0 ≤ z)
    {T : ℝ≥0} (hT : 0 < T) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω => exp (z * scaledHeight T n ω)^2) (clocks (T*n)) ∧
      (∫ ω, exp (z * scaledHeight T n ω)^2 ∂clocks (T*n)) ≤ C := by
  exact scaledHeight_second_of_bounded hz (h.bounded_pressure (by positivity)) hT

theorem log_mgf_limit_of_bounded {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : GOERightTail ν) {T : ℝ≥0} (hT : 0 < T) {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hb : BoundedPressure (2*z))
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → ℝ≥0} (hn : Tendsto n l atTop)
    (hw : TendstoInDistribution (fun i => scaledHeight T (n i)) l (fun x => c*x)
      (fun i => clocks (T*n i)) ν) :
    Tendsto (fun i => slabLogMGF z T (n i)) l (𝓝 (log (∫ x, exp ((z*c)*x) ∂ν))) := by
  obtain ⟨C,hC⟩ := scaledHeight_second_of_bounded hz hb hT
  have hm := weak_mean (hw.continuous_comp (g := fun x => exp (z*x)) (by fun_prop))
    (hn.eventually hC)
  simp only [Function.comp_apply,scaledHeight_exp,← mul_assoc] at hm
  exact hm.log (hν.mgf_pos (mul_nonneg hz hc)).ne'

theorem BetaGrowth.log_mgf_limit (h : BetaGrowth) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : GOERightTail ν) {T : ℝ≥0} (hT : 0 < T) {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → ℝ≥0} (hn : Tendsto n l atTop)
    (hw : TendstoInDistribution (fun i => scaledHeight T (n i)) l (fun x => c*x)
      (fun i => clocks (T*n i)) ν) :
    Tendsto (fun i => slabLogMGF z T (n i)) l (𝓝 (log (∫ x, exp ((z*c)*x) ∂ν))) := by
  exact log_mgf_limit_of_bounded hν hT hc hz (h.bounded_pressure (by positivity)) hn hw

end Calibration

end
end KPZ
