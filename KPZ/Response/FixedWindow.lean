module

public import KPZ.Response.Localization
public import KPZ.Response.WeakCovariance

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

/-- A cofinal sequence of continuum cut radii, in units of the spatial width. -/
def fixedRadius (k n : ℕ) := ⌈(k:ℝ)^2 * spatialWidth n⌉₊

def jointSample (k n : ℕ) (p : Heights × Slice) :=
  ((beta n)⁻¹ * gain walk n 0 p, (beta n)⁻¹ * sampleGap (fixedRadius k n) p)

variable {V : ℝ≥0} {n k : ℕ}

theorem fixedRadius_lower (k n : ℕ) :
    (k:ℝ)^2 * spatialWidth n ≤ fixedRadius k n := Nat.le_ceil _

theorem fixedRadius_width (hk : 1 ≤ k) (hn : 0 < n) :
    spatialWidth n ≤ fixedRadius k n := by
  apply le_trans _ (fixedRadius_lower _ _)
  exact le_mul_of_one_le_left (width_pos_nat hn).le (one_le_pow₀ (by exact_mod_cast hk))

theorem fixedRadius_upper {K : ℝ} (hk : ℕ) (hn : 0 < n) (h : spatialWidth n ≤ K * beta n ^ 2) :
    (fixedRadius hk n : ℝ) ≤ ((hk:ℝ)^2 * K + 1) * beta n ^ 2 := by
  have hp := width_pos_nat hn
  unfold fixedRadius
  have hb := one_le_pow₀ (beta_one_le (n : ℝ≥0)) (n := 2)
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (hk:ℝ))])

theorem WidthUpper.gap (h : WidthUpper) (V : ℝ≥0) (k : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, NormBound (sampleLaw V n)
      (fun x => (beta n)⁻¹ * sampleGap (fixedRadius k n) x) p B := by
  obtain ⟨K,hK,hw⟩ := h
  refine ⟨normalNorm V p * √(2*((k:ℝ)^2*K+1)),?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with n hn hn'
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  apply NormBound.scale _ ha
  apply (sampleGap_norm _ _ _ hp).mono
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (normalNorm_nonneg _ _)
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (fixedRadius_upper k hn' hn) (by norm_num)

theorem covariance_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (A : ℝ) :
    covariance (fun x => A⁻¹ * X x) ((fun x => A⁻¹ * Y x)^2) μ = covariance X (Y^2) μ / A^3 := by
  rw [show ((fun x => A⁻¹ * Y x)^2) = (fun x => (A⁻¹)^2 * (Y^2) x) by
        funext x; simp only [Pi.pow_apply,mul_pow],
    covariance_const_mul_left,covariance_const_mul_right,div_eq_mul_inv,← inv_pow]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {J Δ : Ω → ℝ} {f : ℕ → ℕ}

theorem Localized.fixed_window (h : Localized (walkLaw V)) (hw : WidthUpper)
    (hf : Tendsto f atTop atTop)
    (hj : TendstoInDistribution (fun i => jointSample k (f i)) atTop (fun x => (J x, Δ x))
      (fun i => sampleLaw V (f i)) ν) :
    Tendsto (fun i => cutCov V (f i) (fixedRadius k (f i)) / beta (f i)^3)
      atTop (𝓝 (covariance J (Δ^2) ν)) := by
  obtain ⟨C,_,hc⟩ := h.gain_bound (p := 4) (by norm_num) (by norm_num)
  obtain ⟨B,hb⟩ := hw.gap V k (p := 8) (by norm_num)
  let F (i : ℕ) := fun x => (beta (f i))⁻¹ * gain walk (f i) 0 x
  let G (i : ℕ) := fun x => (beta (f i))⁻¹ * sampleGap (fixedRadius k (f i)) x
  have hd : TendstoInDistribution (fun i x => (F i x,(G i ^ 2) x)) atTop
      (fun x => (J x,(Δ^2) x)) (fun i => sampleLaw V (f i)) ν :=
    hj.continuous_comp (continuous_fst.prodMk (continuous_snd.pow 2))
  have hn : ∀ᶠ i in atTop, NormBound (sampleLaw V (f i)) (F i) 4 C ∧
      NormBound (sampleLaw V (f i)) (G i ^ 2) 4 (B^2) := by
    filter_upwards [hf.eventually hc,hf.eventually hb] with i hi hi'
    exact ⟨hi.scale (zero_lt_one.trans_le (beta_one_le _)),hi'.fourth_square⟩
  apply (weak_covariance hd hn).congr'
  exact Eventually.of_forall fun _ => covariance_scale _ _ _ _

theorem Localized.fixed_window_error (h : Localized (walkLaw V)) (hw : WidthUpper) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      dist (limitCov V n / beta n^3) (cutCov V n (fixedRadius k n) / beta n^3) ≤
        C / (k:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := h.cut hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with n hn hn'
  intro k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast show 0 < k by omega
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hr := fixedRadius_width hk hn'
  have hp := (width_pos_nat hn').trans_le hr
  have hw' : spatialWidth n / fixedRadius k n ≤ 1 / (k:ℝ)^2 := by
    rw [div_le_div_iff₀ hp (by positivity),one_mul,mul_comm]
    exact fixedRadius_lower k n
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < beta n ^ 3),
    abs_sub_comm,div_le_iff₀ (by positivity)]
  exact ((hn _ hr).trans (mul_le_mul_of_nonneg_left hw' (by positivity))).trans_eq (by ring)

/-- Pass through fixed continuum windows and then remove the cutoff using (sr-cut). -/
theorem Localized.limit_of_windows (h : Localized (walkLaw V)) (hw : WidthUpper)
    (hf : Tendsto f atTop atTop) {D : ℕ → Ω → ℝ}
    (hj : ∀ k : ℕ, 1 ≤ k → TendstoInDistribution (fun i => jointSample k (f i)) atTop
      (fun x => (J x,D k x)) (fun i => sampleLaw V (f i)) ν)
    {a : ℝ} (hc : Tendsto (fun k => covariance J (D k ^ 2) ν) atTop (𝓝 a)) :
    Tendsto (fun i => limitCov V (f i) / beta (f i)^3) atTop (𝓝 a) := by
  obtain ⟨C,_,he⟩ := h.fixed_window_error hw
  have hm := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs : 0 < ε/3 := by positivity
  obtain ⟨k,hk,hk',hk''⟩ := ((eventually_ge_atTop 1).and
    (((hm.const_div_atTop C).eventually (gt_mem_nhds hs)).and
      (Metric.tendsto_nhds.mp hc _ hs))).exists
  have hl := h.fixed_window hw hf (hj k hk)
  change C / (k:ℝ)^2 < ε/3 at hk'
  filter_upwards [hf.eventually he, Metric.tendsto_nhds.mp hl _ hs] with i hi hi'
  exact (dist_triangle4 _ _ _ _).trans_lt
    (lt_of_le_of_lt (add_le_add (add_le_add (hi k hk) hi'.le) hk''.le) (by linarith))

end Response

end
end KPZ
