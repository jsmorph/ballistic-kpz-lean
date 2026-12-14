module

public import KPZ.Response.EndpointCoupling
public import KPZ.Independence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

def endpointBox (R : ℕ) (a : ℤ) (ℓ : ℕ) := window a R ∪ window (a+ℓ) R

private def localValue (n R : ℕ) (i : ℤ) (r : History) :=
  restricted n R (-floorSize n R) 0 ((restrict (window i R) r).map (Equiv.addRight i).symm)

private def localDifference (n R : ℕ) (a : ℤ) (ℓ : ℕ) (r : History) :=
  localValue n R (a+ℓ) r - localValue n R a r

private theorem localDifference_eq (n R : ℕ) (a : ℤ) (ℓ : ℕ) :
    localDifference n R a ℓ ∘ (fun ω : Slice => ω (endpointBox R a ℓ)) =ᵐ[clocks n]
      localIncrement n R a ℓ := by
  filter_upwards [clocks_consistent n] with ω hc
  have ha := hc (window a R) (endpointBox R a ℓ) Finset.subset_union_left
  have hb := hc (window (a+ℓ) R) (endpointBox R a ℓ) Finset.subset_union_right
  simp only [Function.comp_apply,localDifference,localValue,localIncrement,localFlat,
    localGain,← ha,← hb]
  rfl

variable {n R ℓ : ℕ} {a b : ℤ}

theorem localIncrement_indep (h : a+ℓ+R < b-R) (n : ℕ) :
    IndepFun (localIncrement n R a ℓ) (localIncrement n R b ℓ) (clocks n) := by
  have hd : Disjoint (endpointBox R a ℓ) (endpointBox R b ℓ) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [endpointBox,Finset.mem_union,mem_window] at hi hj
    omega
  exact ((clocks_indep hd n).comp (φ := localDifference n R a ℓ)
    (ψ := localDifference n R b ℓ) .of_discrete .of_discrete).congr
      (localDifference_eq _ _ _ _) (localDifference_eq _ _ _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y X' Y' : Ω → ℝ} {δ : ℝ} {f : ℝ → ℝ}

private theorem covariance_of_unit (hx : NormBound μ X 1 δ) (hx₂ : MemLp X 2 μ)
    (hy : MemLp Y 2 μ) (hy' : ∀ ω, |Y ω| ≤ 1) : |covariance X Y μ| ≤ 2*δ := by
  have hxy : NormBound μ (X*Y) 1 δ := by
    apply hx.mono_ae (hx₂.aestronglyMeasurable.mul hy.aestronglyMeasurable)
    refine Eventually.of_forall fun ω => ?_
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hy' _)
  have hb : |∫ ω, Y ω ∂μ| ≤ 1 := by
    apply abs_integral_le_integral_abs.trans
    simpa using integral_mono (hy.integrable (by norm_num)).abs
      (integrable_const (1:ℝ)) hy'
  rw [covariance_eq_sub hx₂ hy,two_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (hxy.mean le_rfl) ((mul_le_of_le_one_right (abs_nonneg _) hb).trans
    (hx.mean le_rfl))

theorem EndpointTest.norm (h : EndpointTest ℓ f) (hm : Measurable X) :
    NormBound μ (f ∘ X) 2 1 :=
  NormBound.bounded (h.measurable.comp hm) zero_le_one (fun _ => h.bounded _)

omit [IsProbabilityMeasure μ] in
theorem EndpointTest.error (h : EndpointTest ℓ f) (hℓ : 0 < ℓ) (hm : Measurable X)
    (hm' : Measurable X') (he : NormBound μ (X-X') 1 δ) :
    NormBound μ (f ∘ X - f ∘ X') 1 (δ/√(ℓ:ℝ)) := by
  have hs : 0 < √(ℓ:ℝ) := by positivity
  rw [div_eq_inv_mul]
  apply (he.const_mul (inv_nonneg.mpr hs.le)).mono_ae
    ((h.measurable.comp hm).sub (h.measurable.comp hm')).aestronglyMeasurable
  refine Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply,Function.comp_apply,abs_mul,abs_of_pos (inv_pos.mpr hs)]
  rw [le_inv_mul_iff₀ hs]
  exact h.lipschitz _ _

theorem EndpointTest.covariance_bound (h : EndpointTest ℓ f) (hℓ : 0 < ℓ)
    (hx : Measurable X) (hx' : Measurable X') (hy : Measurable Y) (hy' : Measurable Y')
    (he : NormBound μ (X-X') 1 δ) (he' : NormBound μ (Y-Y') 1 δ)
    (h0 : covariance (f ∘ X') (f ∘ Y') μ = 0) :
    |covariance (f ∘ X) (f ∘ Y) μ| ≤ 4*(δ/√(ℓ:ℝ)) := by
  have hX := (h.norm (μ := μ) hx).finite
  have hX' := (h.norm (μ := μ) hx').finite
  have hY := (h.norm (μ := μ) hy).finite
  have hY' := (h.norm (μ := μ) hy').finite
  have h₁ := covariance_of_unit (h.error hℓ hx hx' he) (hX.sub hX') hY (fun _ => h.bounded _)
  have h₂ := covariance_of_unit (h.error hℓ hy hy' he') (hY.sub hY') hX' (fun _ => h.bounded _)
  rw [covariance_sub_left hX hX' hY] at h₁
  rw [covariance_comm,covariance_sub_right hX' hY hY',h0,sub_zero] at h₂
  linarith [abs_sub_abs_le_abs_sub (covariance (f ∘ X) (f ∘ Y) μ)
    (covariance (f ∘ X') (f ∘ Y) μ)]

variable {ρ : ProbabilityMeasure Equilibrium.Profile}

theorem coding_covariance (hρ : StationarySlopes ρ)
    (h : IntrinsicCoding (stationaryLaw ρ)) (hl : Localized (walkLaw 0)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ R : ℕ, spatialWidth n ≤ R → ∀ ℓ : ℕ, 0 < ℓ →
      ∀ a b : ℤ, a+ℓ+R < b-R → ∀ f : ℝ → ℝ, EndpointTest ℓ f →
        |covariance (f ∘ increment a (a+ℓ)) (f ∘ increment b (b+ℓ)) (stationaryLaw ρ)| ≤
          4*((ℓ*(A*beta n/spatialWidth n)+2*(B*beta n*(spatialWidth n/R)^2))/√(ℓ:ℝ)) := by
  obtain ⟨A,B,hA,hB,hh⟩ := h.approximation hl
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hh] with n hn R hR ℓ hℓ a b hab f hf
  rw [stationary_covariance hρ n a b ℓ hf.measurable]
  have hm (a) := measurable_localIncrement n R a ℓ
  apply hf.covariance_bound hℓ (measurable_outputIncrement _ _) ((hm _).comp measurable_snd)
    (measurable_outputIncrement _ _) ((hm _).comp measurable_snd)
    (hn _ hR a ℓ) (hn _ hR b ℓ)
  have hi := (localIncrement_indep hab n).comp hf.measurable hf.measurable
  have hx := hf.norm (μ := clocks n) (hm a)
  have hy := hf.norm (μ := clocks n) (hm b)
  have h0 := hi.covariance_eq_zero hx.finite hy.finite
  exact (covariance_comp (measurePreserving_snd (μ := stationaryLaw ρ))
    hx.finite.aestronglyMeasurable hy.finite.aestronglyMeasurable).trans h0

end Response

end
end KPZ
