module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
noncomputable section

variable {ι E : Type*} [MeasurableSpace E] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {ν : Measure E} [IsProbabilityMeasure ν] {l : Filter ι} [l.NeBot]
  {X : ∀ i, Ω i → ℝ} {Y : E → ℝ} {C : ℝ}

private theorem truncated_square (h : TendstoInDistribution X l Y μ ν)
    (hC : ∀ᶠ i in l, Integrable (fun ω => X i ω ^ 2) (μ i) ∧
      (∫ ω, X i ω ^ 2 ∂μ i) ≤ C) (n : ℕ) :
    (∫ ω, min (Y ω ^ 2) (n : ℝ) ∂ν) ≤ C := by
  let F : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => min (x^2) (n : ℝ),by fun_prop⟩ n
      (by
        intro x y
        rw [Real.dist_eq]
        change |min (x^2) (n : ℝ) - min (y^2) (n : ℝ)| ≤ n
        have hp (z : ℝ) : 0 ≤ min (z^2) (n : ℝ) := by positivity
        apply abs_sub_le_iff.mpr
        constructor <;> linarith [hp x,hp y,min_le_right (x^2) (n : ℝ),min_le_right (y^2) (n : ℝ)])
  have hw := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h F
  apply le_of_tendsto hw
  filter_upwards [hC] with i hi
  apply le_trans _ hi.2
  exact integral_mono_of_nonneg (Eventually.of_forall fun ω =>
    (show 0 ≤ min (X i ω ^ 2) (n : ℝ) by positivity)) hi.1
      (Eventually.of_forall fun _ => min_le_left _ _)

theorem weak_second_moment (h : TendstoInDistribution X l Y μ ν)
    (hC : ∀ᶠ i in l, Integrable (fun ω => X i ω ^ 2) (μ i) ∧
      (∫ ω, X i ω ^ 2 ∂μ i) ≤ C) :
    Integrable (fun ω => Y ω ^ 2) ν ∧ (∫ ω, Y ω ^ 2 ∂ν) ≤ C := by
  have hm := h.aemeasurable_limit.pow_const (2 : ℕ)
  let F (n : ℕ) (ω : E) := min (Y ω ^ 2) (n : ℝ)
  have hf (n : ℕ) : AEMeasurable (F n) ν := hm.min aemeasurable_const
  have hn (n : ℕ) (ω : E) : 0 ≤ F n ω := by unfold F; positivity
  have hi (n : ℕ) : Integrable (F n) ν := by
    apply Integrable.of_bound (hf n).aestronglyMeasurable (n : ℝ)
    exact Eventually.of_forall fun ω => (Real.norm_of_nonneg (hn n ω)).le.trans (min_le_right _ _)
  have hb : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂ν ≤ ENNReal.ofReal C := by
    apply le_trans (b := ∫⁻ ω, ⨆ n, ENNReal.ofReal (F n ω) ∂ν)
    · apply lintegral_mono
      intro ω
      obtain ⟨n,hn⟩ := exists_nat_ge (Y ω ^ 2)
      apply le_iSup_of_le n
      simp [F,min_eq_left hn]
    have ha (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (F n ω)) ν := (hf n).ennreal_ofReal
    rw [lintegral_iSup' ha (Eventually.of_forall fun _ _ _ h =>
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (truncated_square h hC n)
  have hnn : (0 : E → ℝ) ≤ᵐ[ν] fun ω => Y ω ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have hI : Integrable (fun ω => Y ω ^ 2) ν :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨_,_,hb'⟩ := hC.exists
    exact (integral_nonneg (fun _ => sq_nonneg _)).trans hb'
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn] at hb
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff hC0).mp hb⟩

private def clip {R : ℝ} (hR : 0 < R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min R (max (-R) x), by fun_prop⟩ (2*R)
    (by
      intro x y
      rw [Real.dist_eq]
      change |min R (max (-R) x) - min R (max (-R) y)| ≤ 2*R
      have h (z : ℝ) : -R ≤ min R (max (-R) z) :=
        le_min (by linarith) (le_max_left _ _)
      apply abs_sub_le_iff.mpr
      constructor <;>
        linarith [h x,h y,min_le_left R (max (-R) x),min_le_left R (max (-R) y)])

private theorem clip_error {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x - clip hR x| ≤ x^2 / R := by
  change |x - min R (max (-R) x)| ≤ x^2 / R
  rcases le_total x (-R) with hx|hx
  · rw [max_eq_left hx,min_eq_right (by linarith : -R ≤ R),
      abs_of_nonpos (sub_nonpos.mpr hx),le_div_iff₀ hR]
    nlinarith [sq_nonneg (x+R)]
  rw [max_eq_right hx]
  rcases le_total x R with hx|hx
  · rw [min_eq_right hx,sub_self,abs_zero]
    positivity
  rw [min_eq_left hx,abs_of_nonneg (sub_nonneg.mpr hx),le_div_iff₀ hR]
  nlinarith [sq_nonneg (x-R)]

private theorem integral_clip {R : ℝ} (hR : 0 < R) (hm : AEMeasurable Y ν)
    (hi : Integrable (fun ω => Y ω ^ 2) ν) (hb : (∫ ω, Y ω ^ 2 ∂ν) ≤ C) :
    dist (∫ ω, Y ω ∂ν) (∫ ω, clip hR (Y ω) ∂ν) ≤ C / R := by
  have hy : Integrable Y ν :=
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  have hc : Integrable (fun ω => clip hR (Y ω)) ν :=
    Integrable.of_bound ((clip hR).continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable
      ‖clip hR‖ (Eventually.of_forall fun ω => (clip hR).norm_coe_le_norm (Y ω))
  rw [Real.dist_eq,← integral_sub hy hc]
  apply le_trans abs_integral_le_integral_abs
  apply le_trans (integral_mono (hy.sub hc).abs (hi.div_const R) (fun ω => clip_error hR (Y ω)))
  rw [integral_div]
  exact div_le_div_of_nonneg_right hb hR.le

theorem weak_mean (h : TendstoInDistribution X l Y μ ν)
    (hC : ∀ᶠ i in l, Integrable (fun ω => X i ω ^ 2) (μ i) ∧
      (∫ ω, X i ω ^ 2 ∂μ i) ≤ C) :
    Tendsto (fun i => ∫ ω, X i ω ∂μ i) l (𝓝 (∫ ω, Y ω ∂ν)) := by
  obtain ⟨hi,hb⟩ := weak_second_moment h hC
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : 0 < ε/3 := by positivity
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_id.const_div_atTop C).eventually (gt_mem_nhds hsmall))).exists
  change C/R < ε/3 at hr
  have hw := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h (clip hR)
  filter_upwards [hC,Metric.tendsto_nhds.mp hw (ε/3) hsmall] with i hci hwi
  have h1 := integral_clip hR (h.forall_aemeasurable i) hci.1 hci.2
  have h2 := integral_clip hR h.aemeasurable_limit hi hb
  rw [dist_comm] at h2
  apply lt_of_le_of_lt (dist_triangle4 _ _ _ _)
  exact lt_of_le_of_lt (add_le_add (add_le_add h1 hwi.le) h2) (by linarith)

end
end KPZ
