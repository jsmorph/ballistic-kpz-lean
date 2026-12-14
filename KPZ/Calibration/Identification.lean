module

public import KPZ.Calibration.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

def FinitePressure : Prop :=
  ∀ z : ℝ, 0 < z → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ T : ℝ≥0, 2 ≤ T →
    T * normalizedPressure z n - slabLogMGF z T n ≤ C * log (2*T)

def SlabLimit (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ → ℝ≥0) (a : ℝ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → TendstoInDistribution (fun i => scaledHeight T (n i)) atTop
    (fun x => a * cubeScale T * x) (fun i => clocks (T*n i)) ν

def SubsequenceLimits (ν : Measure ℝ) [IsProbabilityMeasure ν] : Prop :=
  ∀ n : ℕ → ℝ≥0, Tendsto n atTop atTop →
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ a : ℝ, 0 < a ∧ SlabLimit ν (n ∘ m) a

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ → ℝ≥0} {a z : ℝ}

theorem slab_laplace (hν : GOERightTail ν) (ha : 0 < a) (hz : 0 < z) :
    Tendsto (fun T : ℝ≥0 => log (∫ x, exp (z * (a * cubeScale T) * x) ∂ν) / T)
      atTop (𝓝 ((z*a)^3 / 3)) := by
  have hc : Tendsto cubeScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hl := (hν.laplace.comp ((hc.const_mul_atTop ha).const_mul_atTop hz)).mul_const ((z*a)^3)
  rw [show 1 / 3 * (z*a)^3 = (z*a)^3 / 3 by ring] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp_apply,← mul_assoc,mul_pow,cubeScale_cube]
  field_simp

theorem error_limit (C : ℝ) :
    Tendsto (fun T : ℝ≥0 => C * log (2*T) / T) atTop (𝓝 0) := by
  have ht := (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul (2*C)
  rw [mul_zero] at hl
  exact hl.congr fun T => by simp only [Function.comp_apply,id_eq]; ring

theorem SlabLimit.pressure (hw : SlabLimit ν n a) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail ν) (hz : 0 < z) :
    Tendsto (fun i => normalizedPressure z (n i)) atTop (𝓝 ((z*a)^3 / 3)) := by
  have hl := slab_laplace hν ha hz
  have hq (T : ℝ≥0) (hT : 0 < T) :=
    (hg.log_mgf_limit hν hT (mul_pos ha (cubeScale_pos hT)).le hz.le hn (hw T hT)).div_const (T : ℝ)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨T,hT,ht⟩ := ((eventually_gt_atTop 0).and (hl.eventually (lt_mem_nhds hb))).exists
    filter_upwards [(hq T hT).eventually (lt_mem_nhds ht),hn.eventually
      (eventually_gt_atTop 0)] with i hi hp
    apply hi.trans_le
    rw [div_le_iff₀ (NNReal.coe_pos.mpr hT),mul_comm]
    exact slabLogMGF_le hz.le hT hp
  · intro b hb
    obtain ⟨C,_,he⟩ := hf z hz
    have hu := hl.add (error_limit C)
    rw [add_zero] at hu
    obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop 2).and (hu.eventually (gt_mem_nhds hb))).exists
    have hp : 0 < T := lt_of_lt_of_le (by norm_num) hT
    have hq' := (hq T hp).add_const (C * log (2*T) / T)
    filter_upwards [hq'.eventually (gt_mem_nhds ht),hn.eventually he] with i hi hne
    apply lt_of_le_of_lt _ hi
    rw [← add_div,le_div_iff₀ (NNReal.coe_pos.mpr hp),mul_comm]
    linarith [hne T hT]

theorem SlabLimit.coefficient (hw : SlabLimit ν n a) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail ν) : a = cubeScale 3 := by
  have he := tendsto_nhds_unique (hw.pressure ha hn hg hf hν one_pos)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr' ((hn.eventually hg.normalized).mono
      fun _ hi => hi.symm))
  rw [one_mul] at he
  rw [← pow_left_inj₀ ha.le (cubeScale_pos (by norm_num : (0 : ℝ≥0) < 3)).le
    (by decide : 3 ≠ 0),cubeScale_cube]
  norm_num
  linarith

theorem SlabLimit.variance_rate (hw : SlabLimit ν n a) (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail ν)
    {D : ℝ} (hD : 0 < D) (he : a^3 = D^2/16) : D = 4 * √3 := by
  rw [hw.coefficient ha hn hg hf hν,cubeScale_cube] at he
  norm_num at he
  rw [← sq_eq_sq₀ hD.le (by positivity : (0 : ℝ) ≤ 4*√3),mul_pow,sq_sqrt (by norm_num)]
  linarith

theorem SubsequenceLimits.pressure (hw : SubsequenceLimits ν)
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail ν) (hz : 0 < z) :
    Tendsto (normalizedPressure z) atTop (𝓝 (z^3)) := by
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨m,hm,a,ha,hs⟩ := hw n hn
  have hu := hn.comp hm.tendsto_atTop
  have h := hs.pressure ha hu hg hf hν hz
  rw [hs.coefficient ha hu hg hf hν,mul_pow,cubeScale_cube] at h
  refine ⟨m,?_⟩
  simpa [Function.comp_def] using h

theorem SubsequenceLimits.distribution (hw : SubsequenceLimits ν)
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail ν) :
    TendstoInDistribution (fluctuation beta) atTop (fun x => cubeScale 3*x) clocks ν := by
  refine ⟨fun t => (measurable_fluctuation _ t).aemeasurable,by fun_prop,?_⟩
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨m,hm,a,ha,hs⟩ := hw n hn
  have ht := hs 1 one_pos
  have he : cubeScale 1 = 1 := by simp [cubeScale]
  rw [hs.coefficient ha (hn.comp hm.tendsto_atTop) hg hf hν] at ht
  have h1 (t : ℝ≥0) : scaledHeight 1 t = fluctuation beta t := by
    funext ω
    simp [scaledHeight,fluctuation]
  simp only [h1,Function.comp_apply,one_mul,he,mul_one] at ht
  exact ⟨m,ht.tendsto⟩

theorem regular_beta (hg : BetaGrowth)
    (hp : ∀ z, 0 < z → Tendsto (normalizedPressure z) atTop (𝓝 (z^3)))
    (u : ℝ≥0) (hu : 0 < u) :
    Tendsto (fun n => beta (u*n) / beta n) atTop (𝓝 (cubeScale u)) := by
  have hn : ∀ᶠ n in atTop, normalizedPressure 1 (u*n) = 1 :=
    (tendsto_id.const_mul_atTop hu).eventually hg.normalized
  have hl (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => u * normalizedPressure (1/x) n) atTop (𝓝 ((u : ℝ)/x^3)) := by
    have h := (hp (1/x) (one_div_pos.mpr hx)).const_mul (u : ℝ)
    simpa [div_pow,div_eq_mul_inv] using h
  have hc (x : ℝ) (n : ℝ≥0) :
      u * normalizedPressure (1/x) n = ((u*n : ℝ≥0) : ℝ) * pressure (1/(x * beta n)) := by
    simp only [normalizedPressure,div_div,NNReal.coe_mul,mul_assoc]
  have hm {x y : ℝ} (hxy : x ≤ y) (hx : 0 < x) :
      pressure (1/y) ≤ pressure (1/x) :=
    pressure_mono (one_div_pos.mpr (hx.trans_le hxy)).le (one_div_pos.mpr hx).le
      (one_div_le_one_div_of_le hx hxy)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases le_or_gt x 0 with hx'|hx'
    · exact Eventually.of_forall fun n => hx'.trans_lt (div_pos (beta_pos _) (beta_pos _))
    have hlt : 1 < (u : ℝ)/x^3 := by
      rw [one_lt_div (by positivity),← cubeScale_cube u]
      exact pow_lt_pow_left₀ hx hx'.le (by decide)
    filter_upwards [hn,(hl x hx').eventually (lt_mem_nhds hlt)] with n he hh
    rw [lt_div_iff₀ (beta_pos _)]
    by_contra! h
    rw [hc x] at hh
    apply hh.not_ge
    exact le_trans (b := normalizedPressure 1 (u*n))
      (mul_le_mul_of_nonneg_left (hm h (beta_pos _)) (u*n).coe_nonneg) he.le
  · intro x hx
    have hx' := (cubeScale_pos hu).trans hx
    have hgt : (u : ℝ)/x^3 < 1 := by
      rw [div_lt_one (by positivity),← cubeScale_cube u]
      exact pow_lt_pow_left₀ hx (cubeScale_pos hu).le (by decide)
    filter_upwards [hn,(hl x hx').eventually (gt_mem_nhds hgt)] with n he hh
    rw [div_lt_iff₀ (beta_pos _)]
    by_contra! h
    rw [hc x] at hh
    apply hh.not_ge
    exact he.ge.trans (mul_le_mul_of_nonneg_left (hm h (mul_pos hx' (beta_pos _))) (u*n).coe_nonneg)

end Calibration

end
end KPZ
