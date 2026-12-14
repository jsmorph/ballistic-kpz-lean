module

public import KPZ.Response.Pair

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

variable {V t : ℝ≥0} {p : ℝ≥0∞} {K R : ℕ} {a b A B δ : ℝ}

theorem gain_norm_at (h : NormBound (sampleLaw V t) (gain walk t 0) p A) (i : ℤ) :
    NormBound (sampleLaw V t) (gain walk t i) p A :=
  (h.comp (shiftSample_law V t i)).congr (gain_translate V t i)

theorem endpointGap_norm_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℤ → Ω → ℝ} (h : ∀ i, NormBound μ (F i) p A) (hp : 1 ≤ p) (R : ℕ) :
    NormBound μ (endpointGap F R) p (2*A) := by
  rw [two_mul]
  exact (h _).sub (h _) hp

theorem secondGain_bound (hg : NormBound (sampleLaw V t) (gain walk t 0) p A)
    (hg' : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0) p A) (hp : 1 ≤ p) :
    NormBound (doubleLaw V t) (secondGain t) p (2*A) := by
  rw [two_mul]
  exact ((hg'.comp (combine_law V t)).sub (hg.comp measurePreserving_fst) hp).congr
    (secondGain_eq V t).symm

theorem secondLocal_error
    (he : NormBound (sampleLaw V t) (gain walk t 0 - localGain t K a 0) p δ)
    (he' : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0 - localGain (t+t) K b 0) p δ)
    (hp : 1 ≤ p) :
    NormBound (doubleLaw V t) (secondGain t - secondLocal t K a b) p (2*δ) := by
  rw [two_mul]
  apply ((he'.comp (combine_law V t)).sub (he.comp measurePreserving_fst) hp).congr
  filter_upwards [secondGain_eq V t] with x hx
  rw [Pi.sub_apply _ (secondLocal _ _ _ _) x,hx]
  simp only [secondLocal,Pi.sub_apply,Function.comp_apply]
  ring

theorem afterGap_norm (hg : NormBound (sampleLaw V t) (gain walk t 0) p A)
    (hR : NormBound (doubleLaw V t) (pairGap R) p B) (hp : 1 ≤ p) :
    NormBound (doubleLaw V t) (afterGap t R) p (B+2*A) := by
  rw [afterGap_eq]
  exact hR.add ((endpointGap_norm_of (gain_norm_at hg) hp R).comp measurePreserving_fst) hp

theorem localChange_error
    (he : NormBound (sampleLaw V t) (gain walk t 0 - localGain t K a 0) p δ)
    (hp : 1 ≤ p) (R : ℕ) :
    NormBound (doubleLaw V t) (afterGap t R - (pairGap R + localChange t R K a)) p (2*δ) := by
  rw [afterGap_eq]
  have h := endpointGap_norm_of
    (F := fun i => gain walk t i - localGain t K a i) (localGain_error he) hp R
  apply (h.comp measurePreserving_fst).congr
  refine Eventually.of_forall fun x => ?_
  simp only [localChange,endpointGap,Pi.sub_apply,Pi.add_apply,Function.comp_apply]
  ring

theorem cutCov_split (hg : MemLp (gain walk t 0) 2 (sampleLaw V t))
    (hg' : MemLp (gain walk (t+t) 0) 2 (sampleLaw V (t+t))) (R : ℕ) :
    cutCov V (t+t) R = cutCov V t R +
      covariance (secondGain t) (pairGap R ^ 2) (doubleLaw V t) := by
  have hR (s : ℝ≥0) := (sampleGap_norm V s R (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).sq.finite
  have h₁ := covariance_comp (combine_law V t) hg'.aestronglyMeasurable
    (hR (t+t)).aestronglyMeasurable
  have h₂ := covariance_comp (measurePreserving_fst (ν := clocks t)) hg.aestronglyMeasurable
    (hR t).aestronglyMeasurable
  have h₃ : MemLp (pairGap R ^ 2) 2 (doubleLaw V t) :=
    (hR t).comp_measurePreserving measurePreserving_fst
  have ht := covariance_sub_left (hg'.comp_measurePreserving (combine_law V t))
    (hg.comp_measurePreserving measurePreserving_fst) h₃
  have he := covariance_congr (secondGain_eq V t) (EventuallyEq.rfl (f := pairGap R ^ 2))
  rw [he,ht]
  unfold cutCov
  rw [← h₁,← h₂]
  exact (add_sub_cancel _ _).symm

/-- Quantitative endpoint replacement (sr-ends) for the two deposition intervals. -/
theorem ends_estimate (hK : 2*K < R) (hA : A ≤ B) (hδ : δ ≤ B)
    (hg : NormBound (sampleLaw V t) (gain walk t 0) 4 A)
    (hg' : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0) 4 A)
    (he : NormBound (sampleLaw V t) (gain walk t 0 - localGain t K a 0) 4 δ)
    (he' : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0 - localGain (t+t) K b 0) 4 δ)
    (hR : normalNorm V 4 * √(2*R : ℝ) ≤ B) :
    |covariance (secondGain t) (pairGap R ^ 2) (doubleLaw V t) -
      covariance (secondGain t) (afterGap t R ^ 2) (doubleLaw V t)| ≤ 200*δ*B^2 := by
  have h₀ := hg.nonneg
  have h₁ := he.nonneg
  have h₂ := h₀.trans hA
  have hG := (secondGain_bound hg hg' (by norm_num)).down (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hG' := (secondLocal_error he he' (by norm_num)).down (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hD := (pairGap_norm V t R (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mono hR
  have hD' := (afterGap_norm hg hD (by norm_num)).mono (by linarith : B+2*A ≤ 3*B)
  have hl (i : ℤ) := (gain_norm_at hg i).of_sub (localGain_error he i) (by norm_num)
  have hZ : MemLp (localChange t R K a) 4 (doubleLaw V t) :=
    ((endpointGap_norm_of hl (by norm_num) R).comp measurePreserving_fst).finite
  have hz := localChange_mean (fun i => (hl i).finite.integrable (by norm_num)) R
  have hi := ends_independent V t a b (le_refl K) (by omega : K+K < R)
  have hI := (pairGap_norm V t K (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).finite
  have hO := hD.finite.sub hI
  have heD := localChange_error he (by norm_num) R
  have hd : pairGap R = pairGap K + (pairGap R - pairGap K) := (add_sub_cancel _ _).symm
  apply (covariance_ends_error hG (hD.mono (by linarith : B ≤ 3*B)) hD' hG'
    (I := pairGap K) (O := pairGap R - pairGap K)
    (Z := localChange t R K a) (by rw [add_sub_cancel]; exact heD) hd hI hO hZ
    (hi.comp measurable_id measurable_snd) (hi.comp measurable_fst measurable_id) hz).trans
  apply le_trans _ (le_of_eq (show 4*(2*δ)*(3*B)^2 + 2*(2*B+2*B)*(2*δ*(2*(3*B)+2*B)) =
    200*δ*B^2 by ring))
  gcongr

end Response

end
end KPZ
