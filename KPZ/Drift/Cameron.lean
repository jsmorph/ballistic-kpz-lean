module

public import KPZ.Drift.Bridge

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}

def rejoin (a b : ℝ) (w : Line × ℝ) : Line :=
  ⟨fun x => w.1 x + segment a b 1 x / (b-a) * w.2,by fun_prop⟩

@[fun_prop] theorem measurable_rejoin (a b : ℝ) : Measurable (rejoin a b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact ((continuous_eval_const x).measurable.comp measurable_fst).add
    (measurable_const.mul measurable_snd)

theorem rejoin_gap (a b : ℝ) (f : Line) :
    rejoin a b (bridge a b f,gap a b f) = f := by
  ext
  simp [rejoin,bridge]

theorem rejoin_shift (hV : 0 < V) (hab : a < b) (p : ℝ) (f : Line) :
    rejoin a b (bridge a b f,gap a b f + (↑(V*(b-a).toNNReal:ℝ≥0):ℝ)*(p/V)) =
      f + segment a b p := by
  have hv := NNReal.coe_pos.mpr hV
  have hh := sub_pos.mpr hab
  ext x
  simp only [rejoin,bridge,ContinuousMap.coe_mk,NNReal.coe_mul,coe_toNNReal _ hh.le,
    ContinuousMap.add_apply,segment_apply]
  field_simp
  ring

theorem cameron_formula (h : Brownian.Law σ V) (hV : 0 < V) (hab : a < b)
    (p : ℝ) {F : Line → ℝ} (hF : Measurable F) :
    (∫ f, F (f+segment a b p) ∂(σ : Measure Line)) =
      ∫ f, density V a b p f * F f ∂(σ : Measure Line) := by
  have hv := NNReal.coe_pos.mpr hV
  have hh := sub_pos.mpr hab
  have h₀ := Response.tiltedMean_shift (mul_pos hV (toNNReal_pos.mpr hh))
    (measurable_bridge a b) (gap_law h hab.le) (bridge_independent h hab)
    (hF.comp (measurable_rejoin a b)) (p/V)
  simp only [Response.tiltedMean,Function.comp_apply,rejoin_gap,rejoin_shift hV hab] at h₀
  have he : (↑(V*(b-a).toNNReal:ℝ≥0):ℝ)*(p/V)^2/2 = p^2*(b-a)/(2*V) := by
    rw [NNReal.coe_mul,coe_toNNReal _ hh.le]
    field_simp
  rw [he] at h₀
  apply mul_left_cancel₀ (exp_pos (p^2*(b-a)/(2*V))).ne'
  rw [← h₀,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with f
  rw [density,← mul_assoc,← exp_add,add_sub_cancel,mul_comm]

/-- Cameron–Martin change of measure for adding a constant slope on one
compact interval, preserving the value at zero. -/
theorem cameron (h : Brownian.Law σ V) (hV : 0 < V) (hab : a < b) (p : ℝ) :
    (σ : Measure Line).map (fun f => f + segment a b p) =
      (σ : Measure Line).withDensity (fun f => ENNReal.ofReal (density V a b p f)) := by
  have hm : Measurable (fun f : Line => f + segment a b p) :=
    measurable_id.add measurable_const
  let μ := (σ : Measure Line).map (fun f => f + segment a b p)
  let ν := (σ : Measure Line).withDensity (fun f => ENNReal.ofReal (density V a b p f))
  have hi (F : Line → ℝ) (hF : Measurable F) :
      (∫ f, F f ∂μ) = ∫ f, F f ∂ν := by
    rw [integral_map hm.aemeasurable hF.aestronglyMeasurable,cameron_formula h hV hab p hF,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_density V a b p).measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (density_pos _ _ _ _ _).le,smul_eq_mul]
  have hu (S : Set Line) (hS : MeasurableSet S) : μ.real S = ν.real S := by
    rw [← integral_indicator_one hS,← integral_indicator_one hS]
    exact hi _ (measurable_const.indicator hS)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hh : IsFiniteMeasure ν := by
    constructor
    apply lt_of_le_of_ne le_top
    intro he
    have ht := hu univ MeasurableSet.univ
    rw [probReal_univ,measureReal_def,he,ENNReal.toReal_top] at ht
    exact one_ne_zero ht
  exact Measure.ext fun S hS => (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top μ S) (measure_ne_top ν S)).mp (hu S hS)

theorem cameron_prod (h : Brownian.Law σ V) (hV : 0 < V) (hab : a < b)
    (p : ℝ) (ν : FieldLaw) :
    (σ.prod ν : Measure Pair).map (addDrift (segment a b p)) =
      (σ.prod ν : Measure Pair).withDensity (fun w => ENNReal.ofReal (density V a b p w.1)) := by
  have hm : Measurable (fun f : Line => f + segment a b p) :=
    measurable_id.add measurable_const
  rw [ProbabilityMeasure.toMeasure_prod,← prod_withDensity_left
    (continuous_density V a b p).measurable.ennreal_ofReal,← cameron h hV hab p]
  exact ((Measure.map_prod_map (σ : Measure Line) (ν : Measure Intrinsic.Passage)
    hm measurable_id).symm.trans (by rw [Measure.map_id]))

theorem cameron_integral (h : Brownian.Law σ V) (hV : 0 < V) (hab : a < b)
    (p : ℝ) (ν : FieldLaw) {F : Pair → ℝ} (hF : Measurable F) :
    (∫ w, F (addDrift (segment a b p) w) ∂(σ.prod ν : Measure Pair)) =
      ∫ w, density V a b p w.1 * F w ∂(σ.prod ν : Measure Pair) := by
  rw [← integral_map (continuous_addDrift (segment a b p)).measurable.aemeasurable
    hF.aestronglyMeasurable,cameron_prod h hV hab p,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun w : Pair => ENNReal.ofReal (density V a b p w.1))
      ((continuous_density V a b p).measurable.ennreal_ofReal.comp measurable_fst)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _ _ _ _ _).le,smul_eq_mul]

end
end KPZ.Drift
