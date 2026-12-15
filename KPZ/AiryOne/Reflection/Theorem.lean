module

public import KPZ.AiryOne.Reflection.Integral
public import KPZ.AiryOne.Reflection.Decay

public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint

private theorem reindex {J K : Finset ℝ} (h : J = K) (f : J → K)
    (hf : ∀ i : J, (f i : ℝ) = (i:ℝ)) (g : (J → ℝ) → ℝ) :
    (∫ w, g (fun i => gridBrownian J w i) ∂gridGaussian J) =
      ∫ w, g (fun i => gridBrownian K w (f i)) ∂gridGaussian K := by
  subst K
  rw [show f = id from funext fun i => Subtype.ext (hf i)]
  rfl

variable (n : ℕ) (left : Bool) (x z v M : ℝ)

private def sample (i : (flat n).sites) (w : wedgeGrid (flat n) → ℝ) :=
  if scatterFirstHit (flat n) left i z w then
    airyKernel ⟨1,zero_lt_one⟩ (x - sideDistance left i)
      (z + gridBrownian _ w (scatterSite (flat n) i)) v else 0

private theorem sample_eq :
    hittingAiryKernel (flat n) left ⟨1,zero_lt_one⟩ x z v =
      ∑ i : (flat n).sites, ∫ w, sample n left x z v i w ∂gridGaussian (wedgeGrid (flat n)) := by
  unfold hittingAiryKernel
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := reindex (grid_eq n).symm (scatterSite (flat n)) (fun _ => rfl) (fun Y =>
    if 0 ≤ sideDistance left i ∧ z + Y i ≤ (flat n).height i ∧
      (∀ j : (flat n).sites, 0 ≤ sideDistance left j → sideDistance left j < sideDistance left i →
        (flat n).height j < z + Y j) then
      airyKernel ⟨1,zero_lt_one⟩ (x - sideDistance left i) (z + Y i) v else 0)
  refine he.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  dsimp only [sample,scatterFirstHit]
  split
  next hh => exact (ite_eq_left hh).symm
  next hh => exact (ite_eq_right hh).symm

private def charge (i : (flat n).sites) (w : wedgeGrid (flat n) → ℝ) :=
  (if scatterFirstHit (flat n) left i z w then
    scatterWeightAt (scatterSite (flat n) i) (-(M:ℂ)) z w else 0).re

private theorem integrable_charge (i : (flat n).sites) :
    Integrable (charge n left z M i) (gridGaussian (wedgeGrid (flat n))) :=
  (integrable_hit _ _ _ _ _ _).re

private theorem charge_sum :
    (∑ i : (flat n).sites, ∫ w, charge n left z M i w ∂gridGaussian (wedgeGrid (flat n))) ≤
      exp (-M*z) := by
  rw [← integral_finsetSum _ (fun i _ => integrable_charge _ _ _ _ i)]
  simpa only [discount,stopped,Complex.re_sum,charge] using integral_discount n left M z

variable {x z v M}

private theorem sample_le {C b : ℝ} (hC : 0 < C) (hv : b ≤ v) (hM : 0 < M)
    (hd : ∀ t z v : ℝ, b ≤ v-z → |airyKernel ⟨1,zero_lt_one⟩ (x-t) z v| ≤
      C * exp (-M*(v-z)) * exp (-t*M^2))
    (i : (flat n).sites) (w : wedgeGrid (flat n) → ℝ) :
    ‖sample n left x z v i w‖ ≤ C * exp (-M*v) * charge n left z M i w := by
  unfold sample charge
  split
  next hh =>
    have hx : z + gridBrownian _ w (scatterSite (flat n) i) ≤ 0 := hh.2.1
    have hr : |((scatterSite (flat n) i : wedgeGrid (flat n)):ℝ)| = sideDistance left i :=
      abs_eq_scatterSideDistance left i hh.1
    have hb : v ≤ v - (z + gridBrownian _ w (scatterSite (flat n) i)) := by linarith only [hx]
    have he := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hM.le) hx
    rw [Real.norm_eq_abs,real_weight,hr]
    refine (hd _ _ _ (hv.trans hb)).trans ?_
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr hM.le))) hC.le
    · rw [exp_le_exp,neg_mul]
      linarith only [he]
    · exact (exp_pos _).le
    positivity
  simp

theorem hit_bound (x b : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (left : Bool) (z v : ℝ), 0 ≤ z → b ≤ v →
      |hittingAiryKernel (flat n) left ⟨1,zero_lt_one⟩ x z v| ≤ C * exp (-M*(z+v)) := by
  obtain ⟨C,hC,hd⟩ := time_decay x b hM
  refine ⟨C,hC,?_⟩
  intro n left z v _ hv
  rw [sample_eq,← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : (flat n).sites, ∫ w, C * exp (-M*v) * charge n left z M i w
        ∂gridGaussian (wedgeGrid (flat n)) :=
      Finset.sum_le_sum fun i _ => norm_integral_le_of_norm_le
        ((integrable_charge _ _ _ _ i).const_mul _) (ae_of_all _ (sample_le _ _ hC hv hM hd i))
    _ ≤ C * exp (-M*v) * exp (-M*z) := by
      simp_rw [integral_const_mul]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (charge_sum _ _ _ _) (by positivity)
    _ = _ := by rw [mul_assoc,← exp_add,← mul_add,add_comm v]

end
end KPZ.AiryOne.Reflection
