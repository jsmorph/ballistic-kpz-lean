module

public import KPZ.Response.GainData
public import KPZ.Response.CovarianceStability

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

def sampleGap (R : ℕ) : Heights × Slice → ℝ := endpointGap walk R ∘ Prod.fst

theorem sampleGap_norm (V t : ℝ≥0) (R : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    NormBound (sampleLaw V t) (sampleGap R) p (normalNorm V p * √(2*R : ℝ)) :=
  (endpointGap_norm V R hp).comp measurePreserving_fst

theorem sampleGap_mean (V t : ℝ≥0) (R : ℕ) :
    (∫ p, sampleGap R p ∂sampleLaw V t) = 0 := by
  unfold sampleGap sampleLaw
  simp only [Function.comp_apply,integral_fun_fst,probReal_univ,one_smul,endpointGap_mean]

def cutCov (V t : ℝ≥0) (R : ℕ) :=
  covariance (gain walk t 0) (sampleGap R ^ 2) (sampleLaw V t)

def limitCov (V t : ℝ≥0) := limUnder atTop (cutCov V t)

def response (V : ℝ≥0) (n : ℕ) := limitCov V n / (V : ℝ)^2

variable {V t : ℝ≥0} {R S : ℕ} {floor δ : ℝ}

theorem localGain_outer (V t : ℝ≥0) (floor : ℝ) (h : R ≤ S) :
    IndepFun (fun p => (localGain t R floor 0 p,sampleGap R p)) (sampleGap S - sampleGap R)
      (sampleLaw V t) := by
  have hi := (localGain_determined V t floor (i := 0) (R := R) (Finset.Subset.refl _)
    (Finset.Subset.refl _)).pair (endpointGap_determined V t (Finset.Subset.refl _) _)
  have ho := outerGap_determined V t h (Finset.Subset.refl _) ∅
  exact hi.independent ho (data_independent V t Finset.disjoint_sdiff (by simp))

theorem localCov_constant (h : R ≤ S) (hg : MemLp (localGain t R floor 0) 2 (sampleLaw V t)) :
    covariance (localGain t R floor 0) (sampleGap S ^ 2) (sampleLaw V t) =
      covariance (localGain t R floor 0) (sampleGap R ^ 2) (sampleLaw V t) := by
  have hr := (sampleGap_norm V t R (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).finite
  have hs := (sampleGap_norm V t S (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).finite
  have hm : (∫ p, (sampleGap S - sampleGap R) p ∂sampleLaw V t) = 0 := by
    rw [integral_sub' (hs.integrable (by norm_num)) (hr.integrable (by norm_num)),
      sampleGap_mean,sampleGap_mean,sub_zero]
  simpa only [add_sub_cancel] using covariance_outer hg hr (hs.sub hr)
    (localGain_outer V t floor h) hm

theorem cutCov_compare (h : R ≤ S) (hg : MemLp (gain walk t 0) 2 (sampleLaw V t))
    (he : NormBound (sampleLaw V t) (gain walk t 0 - localGain t R floor 0) 2 δ) :
    |cutCov V t R - cutCov V t S| ≤ 4*δ*normalNorm V 4^2*((R : ℝ)+S) := by
  have hg' : MemLp (localGain t R floor 0) 2 (sampleLaw V t) := by
    simpa only [sub_sub_cancel] using hg.sub he.finite
  have h₁ := covariance_error_left hg he (sampleGap_norm V t R (by norm_num))
  have h₂ := covariance_error_left hg he (sampleGap_norm V t S (by norm_num))
  rw [localCov_constant h hg',abs_sub_comm] at h₂
  apply ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans
  rw [mul_pow,mul_pow (normalNorm V 4),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end Response

end
end KPZ
