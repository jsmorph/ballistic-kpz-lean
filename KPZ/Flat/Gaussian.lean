module

public import KPZ.Flat.Determine

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {D : ℝ≥0} {a b : ℝ}

def form (s : Finset ℚ) (L : StrongDual ℝ (s → ℝ)) (f : Line) :=
  L (s.restrict (readLine f))

@[fun_prop] theorem measurable_form (s : Finset ℚ) (L : StrongDual ℝ (s → ℝ)) :
    Measurable (form s L) :=
  L.continuous.measurable.comp ((Finset.measurable_restrict _).comp readLine_embedding.measurable)

theorem form_gaussian (h : Brownian.Law σ D) (s : Finset ℚ) (L : StrongDual ℝ (s → ℝ)) :
    ∃ v : ℝ≥0, (σ : Measure Line).map (form s L) = gaussianReal 0 v := by
  let X := fun f => s.restrict (readLine f)
  have hg : HasGaussianLaw X (σ : Measure Line) :=
    (h.gaussian.comp_right (fun q : ℚ => (q:ℝ))).hasGaussianLaw s
  have hz : (∫ f, X f ∂(σ : Measure Line)) = 0 := by
    funext i
    let A : (s → ℝ) →L[ℝ] ℝ := .proj i
    exact (A.integral_comp_comm hg.integrable).symm.trans (h.centered _)
  have he := (hg.map L).map_eq_gaussianReal
  simp only [Function.comp_apply,L.integral_comp_comm hg.integrable,hz,map_zero] at he
  exact ⟨_,he⟩

theorem form_phase (h : Brownian.Law σ D) (s : Finset ℚ) (L : StrongDual ℝ (s → ℝ)) :
    ∃ v : ℝ≥0, ∀ a : ℝ, (∫ f, phase (a * form s L f) ∂(σ : Measure Line)) =
      Complex.exp (-(v:ℂ)*(a:ℂ)^2/2) := by
  obtain ⟨v,hv⟩ := form_gaussian h s L
  refine ⟨v,fun a => ?_⟩
  have he := charFun_gaussianReal (μ := 0) (v := v) a
  rw [← hv,charFun_apply_real,integral_map (measurable_form _ _).aemeasurable (by fun_prop)] at he
  simpa [phase,neg_div] using he

def rotate (a b : ℝ) (w : Line × Line) : Line := a • w.1 + b • w.2

@[fun_prop] theorem measurable_rotate (a b : ℝ) : Measurable (rotate a b) := by
  unfold rotate
  fun_prop

theorem rotate_law (h : Brownian.Law σ D) (hab : a^2+b^2 = 1) :
    MeasurePreserving (rotate a b) (σ.prod σ : Measure (Line × Line)) (σ : Measure Line) := by
  refine ⟨measurable_rotate a b,determine readLine_embedding ?_⟩
  intro s L
  change (∫ f, phase (form s L f) ∂(Measure.map (rotate a b) _)) =
    ∫ f, phase (form s L f) ∂(σ : Measure Line)
  rw [integral_map (measurable_rotate _ _).aemeasurable (by fun_prop)]
  have he (w : Line × Line) : phase (form s L (rotate a b w)) =
      phase (a * form s L w.1) * phase (b * form s L w.2) := by
    change phase (L (a • s.restrict (readLine w.1) + b • s.restrict (readLine w.2))) = _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,phase_sum]
    rfl
  simp_rw [he]
  obtain ⟨v,hv⟩ := form_phase h s L
  have h₀ := hv 1
  simp only [one_mul,Complex.ofReal_one,one_pow,mul_one] at h₀
  rw [ProbabilityMeasure.toMeasure_prod,integral_prod_mul (fun f => phase (a * form s L f)) (fun f => phase (b * form s L f)),
    hv,hv,h₀,← Complex.exp_add]
  congr 1
  have hd : (a:ℂ)^2+(b:ℂ)^2 = 1 := by exact_mod_cast hab
  linear_combination -(v:ℂ)/2 * hd

theorem neg_law (h : Brownian.Law σ D) :
    MeasurePreserving (fun f : Line => -f) (σ : Measure Line) σ := by
  have hr := (rotate_law h (a := -1) (b := 0) (by norm_num)).map_eq
  have he : rotate (-1) 0 = (fun f : Line => -f) ∘ Prod.fst := by
    funext w
    simp [rotate]
  rw [he,ProbabilityMeasure.toMeasure_prod,← Measure.map_map (by fun_prop) measurable_fst,
    measurePreserving_fst.map_eq] at hr
  exact ⟨by fun_prop,hr⟩

def difference (w : Line × Line) := (√2)⁻¹ • (w.1-w.2)

theorem difference_law (h : Brownian.Law σ D) :
    MeasurePreserving difference (σ.prod σ : Measure (Line × Line)) σ := by
  have he : difference = rotate (√2)⁻¹ (-(√2)⁻¹) := by
    funext w
    simp [difference,rotate,sub_eq_add_neg]
  rw [he]
  apply rotate_law h
  rw [neg_sq,inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num

end
end KPZ.Flat
