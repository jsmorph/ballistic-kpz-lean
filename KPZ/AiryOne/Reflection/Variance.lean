module

public import KPZ.AiryOne.Reflection.Step

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint


variable {n : ℕ}

theorem variance (i : wedgeGrid (flat n)) :
    (gridIncrementVariance _ i : ℝ) ≤ 2 / radius n := by
  let J := wedgeGrid (flat n)
  let S := insert (0:ℝ) ((J.filter fun u => 0 < (i:ℝ)*u ∧ |u| < |(i:ℝ)|).image abs)
  have hS : (0:ℝ) ∈ S := Finset.mem_insert_self _ _
  have hp : 0 < 1/radius n := one_div_pos.mpr (radius_pos n)
  have he : |(i:ℝ)| - 1/radius n ≤ S.max' ⟨0,hS⟩ := by
    rcases le_or_gt |(i:ℝ)| (1/radius n) with h|h
    · exact (sub_nonpos.mpr h).trans (Finset.le_max' _ _ hS)
    obtain ⟨l,hl⟩ : ∃ l : Bool, 0 ≤ sideDistance l i := by
      rcases le_total 0 (i:ℝ) with h|h
      · exact ⟨false,h⟩
      exact ⟨true,neg_nonneg.mpr h⟩
    rw [abs_eq_scatterSideDistance l i hl] at h ⊢
    obtain ⟨j,hj,hji⟩ := previous (n:=n) ⟨i,grid_mem i⟩ (left:=l) (hp.trans h)
    change sideDistance l j = sideDistance l i - 1/radius n at hji
    have hjp := hji.trans_gt (sub_pos.mpr h)
    have hjl := hji.trans_lt (sub_lt_self _ hp)
    apply Finset.le_max'
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨(j:ℝ),Finset.mem_filter.mpr ⟨(scatterSite (flat n) j).prop,
      ⟨((scatterCell_condition l i j hl).mpr ⟨hjp,hjl.le⟩).1,?_⟩⟩,?_⟩
    · rwa [abs_eq_scatterSideDistance l j hj,abs_eq_scatterSideDistance l i hl]
    exact (abs_eq_scatterSideDistance l j hj).trans hji
  unfold gridIncrementVariance
  rw [Real.coe_toNNReal']
  refine max_le ?_ ((div_pos zero_lt_two (radius_pos n)).le)
  rw [show (2:ℝ) / radius n = 2 * (1/radius n) by ring]
  exact mul_le_mul_of_nonneg_left (sub_le_comm.mp he) (by norm_num)

variable {J : Finset ℝ}

theorem integrable_exp (i : J) (c : ℝ) :
    Integrable (fun w => exp (c * w i)) (gridGaussian J) := by
  have h := integrable_scatterGaussianExp (J := J) (fun j => if j = i then c else 0)
  unfold scatterGaussianExp at h
  simpa [ite_mul] using h

theorem integral_exp (i : J) (c : ℝ) :
    (∫ w, exp (c * w i) ∂gridGaussian J) =
      exp ((gridIncrementVariance J i : ℝ) * c^2 / 2) := by
  simpa [scatterGaussianExp,ite_mul,ite_pow,mul_ite,ite_div] using
    (integral_scatterGaussianExp (J := J) (fun j => if j = i then c else 0))

end
end KPZ.AiryOne.Reflection
