module

public import KPZ.Response.GaussianWalk
public import KPZ.Response.NormBound

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

def normalNorm (V : ℝ≥0) (p : ℝ≥0∞) := lpNorm id p (gaussianReal 0 V)

theorem normalNorm_nonneg (V : ℝ≥0) (p : ℝ≥0∞) : 0 ≤ normalNorm V p := lpNorm_nonneg

theorem normalNorm_scale (V u : ℝ≥0) (p : ℝ≥0∞) :
    normalNorm (u*V) p = normalNorm V p * √(u : ℝ) := by
  let c := √(u : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have he : NNReal.mk (c^2) (sq_nonneg c) = u := NNReal.eq (Real.sq_sqrt u.coe_nonneg)
  have h : MeasurePreserving (fun x : ℝ => c*x) (gaussianReal 0 V) (gaussianReal 0 (u*V)) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,he,mul_zero]
  have ha : AEStronglyMeasurable (id : ℝ → ℝ) (gaussianReal 0 (u*V)) :=
    measurable_id.aestronglyMeasurable
  unfold normalNorm
  rw [← toReal_eLpNorm,← eLpNorm_comp_measurePreserving ha h,toReal_eLpNorm]
  change lpNorm (c • (id : ℝ → ℝ)) p (gaussianReal 0 V) = _
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hc,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
  {V : ℝ≥0} {p : ℝ≥0∞}

theorem normalNorm_bound (h : MeasurePreserving X μ (gaussianReal 0 V)) (hp : p ≠ ∞) :
    NormBound μ X p (normalNorm V p) :=
  (show NormBound (gaussianReal 0 V) id p (normalNorm V p) from
    ⟨memLp_id_gaussianReal' p hp,le_rfl⟩).comp h

theorem walk_norm (V : ℝ≥0) (i : ℤ) (hp : p ≠ ∞) :
    NormBound (walkLaw V) (walk i) p (normalNorm V p * √(i.natAbs : ℝ)) := by
  simpa only [normalNorm_scale,NNReal.coe_natCast] using normalNorm_bound (walk_law V i) hp

theorem walk_integrable (V : ℝ≥0) (i : ℤ) : Integrable (walk i) (walkLaw V) :=
  ((walk_norm V i (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).finite.integrable le_rfl)

theorem endpointGap_norm (V : ℝ≥0) (R : ℕ) (hp : p ≠ ∞) :
    NormBound (walkLaw V) (endpointGap walk R) p (normalNorm V p * √(2*R : ℝ)) := by
  simpa only [normalNorm_scale,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] using
    normalNorm_bound (endpointGap_law V R) hp

end Response

end
end KPZ
