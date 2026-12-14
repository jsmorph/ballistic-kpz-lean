module

public import KPZ.Response.CovarianceTail
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

structure NormBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (p : ℝ≥0∞) (A : ℝ) : Prop where
  finite : MemLp X p μ
  bound : lpNorm X p μ ≤ A

theorem holder_four : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} {X Y : Ω → ℝ} {A B : ℝ} {p q r : ℝ≥0∞}

theorem NormBound.nonneg (h : NormBound μ X p A) : 0 ≤ A := lpNorm_nonneg.trans h.bound

theorem NormBound.mono (h : NormBound μ X p A) (ha : A ≤ B) : NormBound μ X p B :=
  ⟨h.finite,h.bound.trans ha⟩

theorem NormBound.congr (h : NormBound μ X p A) (he : X =ᵐ[μ] Y) : NormBound μ Y p A := by
  refine ⟨(memLp_congr_ae he).mp h.finite,?_⟩
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae he,toReal_eLpNorm]
  exact h.bound

theorem NormBound.comp (h : NormBound μ X p A) {f : Λ → Ω} (hf : MeasurePreserving f ν μ) :
    NormBound ν (X ∘ f) p A := by
  refine ⟨h.finite.comp_measurePreserving hf,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_comp_measurePreserving h.finite.aestronglyMeasurable hf,toReal_eLpNorm]
  exact h.bound

theorem NormBound.add (h : NormBound μ X p A) (h' : NormBound μ Y p B) (hp : 1 ≤ p) :
    NormBound μ (X+Y) p (A+B) :=
  ⟨h.finite.add h'.finite,(lpNorm_add_le h.finite hp).trans (add_le_add h.bound h'.bound)⟩

theorem NormBound.sub (h : NormBound μ X p A) (h' : NormBound μ Y p B) (hp : 1 ≤ p) :
    NormBound μ (X-Y) p (A+B) :=
  ⟨h.finite.sub h'.finite,(lpNorm_sub_le h.finite hp).trans (add_le_add h.bound h'.bound)⟩

theorem NormBound.mul (h : NormBound μ X p A) (h' : NormBound μ Y q B)
    [p.HolderTriple q r] : NormBound μ (X*Y) r (A*B) := by
  have he : eLpNorm (X*Y) r μ ≤ eLpNorm X p μ * eLpNorm Y q μ :=
    eLpNorm_smul_le_mul_eLpNorm h.finite.aestronglyMeasurable h'.finite.aestronglyMeasurable
  refine ⟨h.finite.mul h'.finite,?_⟩
  rw [← toReal_eLpNorm]
  apply (ENNReal.toReal_mono
    (ENNReal.mul_ne_top h.finite.eLpNorm_ne_top h'.finite.eLpNorm_ne_top) he).trans
  rw [ENNReal.toReal_mul,toReal_eLpNorm,toReal_eLpNorm]
  exact mul_le_mul h.bound h'.bound lpNorm_nonneg h.nonneg

theorem NormBound.sq (h : NormBound μ X 4 A) : NormBound μ (X^2) 2 (A^2) := by
  have := holder_four
  rw [pow_two,pow_two]
  exact h.mul h

theorem NormBound.sixth (h : NormBound μ X 6 A) : SixthBound μ X (A^6) := by
  refine ⟨h.finite,?_⟩
  apply le_trans _ (pow_le_pow_left₀ lpNorm_nonneg h.bound 6)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.finite.aestronglyMeasurable]
  norm_num [Real.norm_eq_abs]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num [Even.pow_abs (by decide : Even 6)]

variable [IsProbabilityMeasure μ]

theorem NormBound.down (h : NormBound μ X p A) (hp : q ≤ p) : NormBound μ X q A := by
  refine ⟨h.finite.mono_exponent hp,?_⟩
  rw [← toReal_eLpNorm]
  apply (ENNReal.toReal_mono h.finite.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hp)).trans
  rw [toReal_eLpNorm]
  exact h.bound

theorem NormBound.mean_abs (h : NormBound μ X p A) (hp : 1 ≤ p) :
    (∫ ω, |X ω| ∂μ) ≤ A := by
  simpa only [lpNorm_one_eq_integral_norm h.finite.aestronglyMeasurable,Real.norm_eq_abs] using (h.down hp).bound

theorem NormBound.mean (h : NormBound μ X p A) (hp : 1 ≤ p) :
    |∫ ω, X ω ∂μ| ≤ A :=
  abs_integral_le_integral_abs.trans (h.mean_abs hp)

theorem NormBound.covariance (h : NormBound μ X 2 A) (h' : NormBound μ Y 2 B) :
    |ProbabilityTheory.covariance X Y μ| ≤ 2*A*B := by
  rw [covariance_eq_sub h.finite h'.finite]
  apply (abs_sub _ _).trans
  rw [abs_mul,two_mul,add_mul]
  exact add_le_add ((h.mul h').mean le_rfl) (mul_le_mul (h.mean (by norm_num))
    (h'.mean (by norm_num)) (abs_nonneg _) h.nonneg)

end Response

end
end KPZ
