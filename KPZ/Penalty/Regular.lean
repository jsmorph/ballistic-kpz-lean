module

public import KPZ.Penalty.WeakLimit

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Weak

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : ℕ → X → ℝ}

theorem positive_identity {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hmu : Measurable u) (hmv : Measurable v) :
    positive μ (u+v) + positive μ (-u) + positive μ (-v) =
      positive μ (-(u+v)) + positive μ u + positive μ v := by
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_add,positive_coe hu,positive_coe hv,positive_coe hu.neg,
    positive_coe hv.neg,positive_coe (hu.add hv),positive_coe (hu.add hv).neg]
  rw [← withDensity_add_left (hmu.add hmv).ennreal_ofReal,
    ← withDensity_add_left ((hmu.add hmv).ennreal_ofReal.add hmu.neg.ennreal_ofReal),
    ← withDensity_add_left (hmu.add hmv).neg.ennreal_ofReal,
    ← withDensity_add_left ((hmu.add hmv).neg.ennreal_ofReal.add hmu.ennreal_ofReal)]
  congr 1
  funext x
  simp only [Pi.add_apply,Pi.neg_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_ofReal']
  linarith [max_zero_sub_max_neg_zero_eq_self (u x+v x),
    max_zero_sub_max_neg_zero_eq_self (u x),max_zero_sub_max_neg_zero_eq_self (v x)]

variable [TopologicalSpace X] [BorelSpace X]

/-- The absolutely continuous part of the weak limit of `f n dμ`, expressed as a density. -/
def regular (μ : Measure X) (f : ℕ → X → ℝ) (x : X) :=
  density μ (limit μ f) x - density μ (limit μ (-f)) x

theorem measurable_regular (μ : Measure X) (f : ℕ → X → ℝ) : Measurable (regular μ f) :=
  (density_measurable _ _).sub (density_measurable _ _)

theorem integrable_regular (μ : Measure X) (f : ℕ → X → ℝ) : Integrable (regular μ f) μ :=
  (density_integrable _ _).sub (density_integrable _ _)

theorem regular_neg (μ : Measure X) (f : ℕ → X → ℝ) : regular μ (-f) = -regular μ f := by
  funext
  simp [regular]

variable [T2Space X] [CompactSpace X] [HasOuterApproxClosed X]

theorem Bounded.identity (hf : Bounded μ f) (hg : Bounded μ g) :
    limit μ (f+g) + limit μ (-f) + limit μ (-g) =
      limit μ (-(f+g)) + limit μ f + limit μ g := by
  have h₁ := (((hf.add hg).converges.add hf.neg.converges).add hg.neg.converges)
  have h₂ := ((((hf.add hg).neg.converges).add hf.converges).add hg.converges)
  apply tendsto_nhds_unique _ h₂
  apply h₁.congr'
  exact Eventually.of_forall fun n => positive_identity (hf.integrable n) (hg.integrable n)
    (hf.measurable n) (hg.measurable n)

variable [IsFiniteMeasure μ]

theorem Bounded.regular_add (hf : Bounded μ f) (hg : Bounded μ g) :
    regular μ (f+g) =ᵐ[μ] regular μ f + regular μ g := by
  have hd (a b c : FiniteMeasure X) :
      density μ (a+b+c) =ᵐ[μ] density μ a + density μ b + density μ c := by
    filter_upwards [density_add (μ := μ) (a+b) c,density_add (μ := μ) a b] with x hx hy
    rw [hx,Pi.add_apply,hy,Pi.add_apply _ (density μ c)]
  have h₁ := hd (limit μ (f+g)) (limit μ (-f)) (limit μ (-g))
  rw [hf.identity hg] at h₁
  have h₂ := hd (limit μ (-(f+g))) (limit μ f) (limit μ g)
  filter_upwards [h₁.symm.trans h₂] with x h
  simp only [regular,Pi.add_apply] at *
  linarith

theorem Bounded.regular_sub (hf : Bounded μ f) (hg : Bounded μ g) :
    regular μ (f-g) =ᵐ[μ] regular μ f - regular μ g := by
  simpa only [sub_eq_add_neg,regular_neg] using hf.regular_add hg.neg

omit [T2Space X] [CompactSpace X] in
theorem regular_const {u : X → ℝ} (hm : Measurable u) (hi : Integrable u μ) :
    regular μ (fun _ => u) =ᵐ[μ] u := by
  filter_upwards [Measure.rnDeriv_withDensity μ hm.ennreal_ofReal,
    Measure.rnDeriv_withDensity μ hm.neg.ennreal_ofReal] with x hx hy
  rw [regular,show -(fun _ : ℕ => u) = (fun _ => -u) by rfl,limit_const,limit_const,
    density,density,positive_coe hi,positive_coe hi.neg,hx,hy]
  rw [ENNReal.toReal_ofReal',ENNReal.toReal_ofReal',Pi.neg_apply,max_zero_sub_max_neg_zero_eq_self]

omit [IsFiniteMeasure μ] in
theorem Bounded.mass (hf : Bounded μ f) :
    Tendsto (fun n => ((positive μ (f n)).mass:ℝ)) (Ultrafilter.of (atTop : Filter ℕ))
      (𝓝 ((limit μ f).mass:ℝ)) :=
  (NNReal.continuous_coe.tendsto _).comp hf.converges.mass

omit [IsFiniteMeasure μ] in
theorem Bounded.zero_limit (hf : Bounded μ f)
    (h : Tendsto (fun n => ∫ x, |f n x| ∂μ) atTop (𝓝 0)) : limit μ f = 0 := by
  apply (limit μ f).mass_zero_iff.mp
  apply NNReal.coe_eq_zero.mp
  apply tendsto_nhds_unique hf.mass
  exact (squeeze_zero (fun n => NNReal.coe_nonneg _) (fun n => positive_mass_le (hf.integrable n))
    h).mono_left (Ultrafilter.of_le _)

omit [IsFiniteMeasure μ] in
theorem Bounded.zero (hf : Bounded μ f)
    (h : Tendsto (fun n => ∫ x, |f n x| ∂μ) atTop (𝓝 0)) : regular μ f =ᵐ[μ] 0 := by
  have h' := hf.neg.zero_limit (by simpa using h)
  exact ae_of_all _ fun x => by rw [regular,hf.zero_limit h,h',sub_self,Pi.zero_apply]

omit [IsFiniteMeasure μ] in
theorem Bounded.nonneg (hf : Bounded μ f) (h : ∀ n x, 0 ≤ f n x) :
    0 ≤ᵐ[μ] regular μ f := by
  have hz : limit μ (-f) = 0 := by
    apply tendsto_nhds_unique hf.neg.converges
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun n => FiniteMeasure.toMeasure_injective ?_
    rw [FiniteMeasure.toMeasure_zero,positive_coe (hf.neg.integrable n),← withDensity_zero (μ := μ)]
    congr 1
    funext x
    exact (ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (h n x))).symm
  filter_upwards [Measure.rnDeriv_zero μ] with x hx
  simp only [regular,hz,density,FiniteMeasure.toMeasure_zero,hx,Pi.zero_apply,ENNReal.toReal_zero,
    sub_zero]
  exact ENNReal.toReal_nonneg

theorem Bounded.mono (hf : Bounded μ f) (hg : Bounded μ g) (h : ∀ n x, f n x ≤ g n x) :
    regular μ f ≤ᵐ[μ] regular μ g := by
  filter_upwards [hg.regular_sub hf,(hg.sub hf).nonneg (fun n x => sub_nonneg.mpr (h n x))]
    with x hx hy
  rw [hx,Pi.sub_apply,Pi.zero_apply] at hy
  exact sub_nonneg.mp hy

omit [IsFiniteMeasure μ] in
theorem Bounded.integral_le (hf : Bounded μ f) (h : ∀ n x, 0 ≤ f n x) {C : ℝ}
    (hc : ∀ n, (∫ x, f n x ∂μ) ≤ C) : (∫ x, regular μ f x ∂μ) ≤ C := by
  apply le_trans (integral_mono (integrable_regular μ f) (density_integrable μ (limit μ f))
    (fun _ => sub_le_self _ ENNReal.toReal_nonneg))
  apply (integral_density_le _ _).trans
  apply le_of_tendsto hf.mass
  refine Eventually.of_forall fun n => (positive_mass_le (hf.integrable n)).trans ?_
  simpa only [abs_of_nonneg (h n _)] using hc n

omit [IsFiniteMeasure μ] in
theorem Bounded.integral_nonneg [IsProbabilityMeasure μ] (hf : Bounded μ f) {C : ℝ}
    (hc : ∀ n x, f n x ≤ C) (hm : ∀ n, (∫ x, f n x ∂μ) = 0) :
    0 ≤ ∫ x, regular μ f x ∂μ := by
  have hh := Bounded.const (μ := μ) measurable_const (integrable_const C)
  have hb := hh.sub hf
  have h := hb.integral_le (fun n x => sub_nonneg.mpr (hc n x)) (C := C) (by
    intro n
    simp only [Pi.sub_apply,integral_sub (integrable_const C) (hf.integrable n),hm]
    simp)
  have he : regular μ ((fun _ : ℕ => fun _ => C)-f) =ᵐ[μ] fun x => C - regular μ f x := by
    filter_upwards [hh.regular_sub hf,regular_const (μ := μ) measurable_const (integrable_const C)]
      with x hx hy
    rw [hx,Pi.sub_apply,hy]
  rw [integral_congr_ae he,integral_sub (integrable_const C) (integrable_regular μ f)] at h
  simpa using h

omit [IsFiniteMeasure μ] in
theorem Bounded.limit_map (hf : Bounded μ f) {e : X → X} (he : MeasurePreserving e μ μ)
    (he' : MeasurableEmbedding e) (hec : Continuous e) :
    (limit μ (fun n x => f n (e x))).map e = limit μ f := by
  apply tendsto_nhds_unique _ hf.converges
  have ht := (hf.comp he he').converges
  apply (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hec).congr'
  refine Eventually.of_forall fun n => FiniteMeasure.toMeasure_injective ?_
  rw [FiniteMeasure.toMeasure_map,positive_coe ((hf.comp he he').integrable n),
    positive_coe (hf.integrable n)]
  ext s hs
  rw [Measure.map_apply he.measurable hs,withDensity_apply _ hs,
    withDensity_apply _ (he.measurable hs)]
  exact ((setLIntegral_map (μ := μ) hs (hf.measurable n).ennreal_ofReal he.measurable).symm.trans
    (by rw [he.map_eq]))

theorem Bounded.density_comp (hf : Bounded μ f) {e : X → X} (he : MeasurePreserving e μ μ)
    (he' : MeasurableEmbedding e) (hec : Continuous e) :
    density μ (limit μ (fun n x => f n (e x))) =ᵐ[μ]
      fun x => density μ (limit μ f) (e x) := by
  have h := he'.rnDeriv_map ((limit μ (fun n x => f n (e x))) : Measure X) μ
  rw [← FiniteMeasure.toMeasure_map,hf.limit_map he he' hec,he.map_eq] at h
  exact h.mono fun _ hx => congrArg ENNReal.toReal hx.symm

theorem Bounded.regular_comp (hf : Bounded μ f) {e : X → X} (he : MeasurePreserving e μ μ)
    (he' : MeasurableEmbedding e) (hec : Continuous e) :
    regular μ (fun n x => f n (e x)) =ᵐ[μ] fun x => regular μ f (e x) := by
  filter_upwards [hf.density_comp he he' hec,hf.neg.density_comp he he' hec] with x hx hy
  exact congrArg₂ (· - ·) hx hy

end Weak

end
end KPZ.Penalty
