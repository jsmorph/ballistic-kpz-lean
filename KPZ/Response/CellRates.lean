module

public import KPZ.Calibration.KernelTail
public import KPZ.Calibration.KernelExtension

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration
open scoped ENNReal

namespace Usable

variable {z : ℝ}

theorem cell_mgf_bound (hg : BetaGrowth) (hk : KernelEstimates) (hz : 0 < z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop,
      cellMGF (cellSize t) (z / beta t) t ≤ K := by
  obtain ⟨M,hM,hm⟩ := hk.crossing.bound hz.le
  obtain ⟨L,hl⟩ := hg.bounded_pressure hz.le
  refine ⟨M * exp (2*L),by positivity,?_⟩
  filter_upwards [hm,hl,eventually_gt_atTop 0] with t ht hl ht'
  apply (ht.2 t).trans
  apply mul_le_mul_of_nonneg_left _ hM.le
  apply (centeredMGF_le (div_pos hz (beta_pos _)).le (add_pos ht' ht')).trans
  apply exp_monotone
  rw [NNReal.coe_add]
  unfold normalizedPressure at hl
  linarith only [hl]

def Rates (r z K : ℝ) (t : ℝ≥0) : Prop :=
  ∀ j : ℤ, CellBound (cellSize t) (z / beta t) t j (exp (-(|(j:ℝ)|^r / 2)) * K)

private theorem rates (hg : BetaGrowth) (hk : KernelEstimates)
    {r D : ℝ} (hD : 1 ≤ D) (hz : 1/2 ≤ z)
    (h : ∀ᶠ t : ℝ≥0 in atTop, ∀ j : ℤ, 4*D*((1:ℝ)+1) < |(j:ℝ)|^r →
      (clocks (1*t)).real (cheapConnection t 1 j (|(j:ℝ)|^r)) ≤ D * exp (-|(j:ℝ)|^r)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, Rates r z K t := by
  have hd := zero_lt_one.trans_le hD
  have hz' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz
  obtain ⟨A,hA,ha⟩ := cell_mgf_bound hg hk hz'
  obtain ⟨B,hB,hb⟩ := cell_mgf_bound hg hk (show 0 < 2*z by positivity)
  let K := 1 + D + B + exp (4*D)*A
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [ha,hb,h,eventually_gt_atTop 0] with t ha hb ht ht' j
  have hm := cellSize_pos ht'
  let u := |(j:ℝ)|^r
  have hu : 0 ≤ u := by unfold u; positivity
  rcases le_or_gt u (4*D*(1+1)) with hj|hj
  · apply (cell_bound hm (div_pos hz' (beta_pos _)).le t j).mono
    refine ha.trans ?_
    rw [← div_le_iff₀' (exp_pos _),div_eq_mul_inv,← exp_neg,neg_neg,mul_comm]
    have h₁ := mul_le_mul_of_nonneg_right (exp_monotone
      (show u/2 ≤ 4*D by linarith only [hj])) hA.le
    exact h₁.trans (le_add_of_nonneg_left (by positivity))
  have hd := cell_bound_outside hm hd.le hz'.le
    (by linarith : 2*(u/2) ≤ u)
    (by linarith only [mul_le_mul_of_nonneg_right hz hu])
    (cheapConnection_measurable _ _ _ _) (ht j hj)
    (fun h' hx hy he => le_of_not_gt fun hv => h' ⟨_,_,_,hx,hy,he,hv⟩)
  rw [one_mul] at hd
  refine hd.mono (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  exact (add_le_add le_rfl hb).trans (le_add_of_nonneg_right (by positivity))

theorem pair_rates (hg : BetaGrowth) (hk : KernelEstimates) :
    ∃ r A B : ℝ, 0 < r ∧ 0 < A ∧ 0 < B ∧ ∀ᶠ t : ℝ≥0 in atTop,
      Rates r (1/2) A t ∧ Rates r 1 B t := by
  obtain ⟨r,D,hr,hD,h⟩ := hk.cheap_tail
  have hh := h.mono fun _ ht => ht 1 le_rfl
  obtain ⟨A,hA,ha⟩ := rates hg hk hD le_rfl hh
  obtain ⟨B,hB,hb⟩ := rates hg hk hD (by norm_num : (1:ℝ)/2 ≤ 1) hh
  exact ⟨r,A,B,hr,hA,hB,ha.and hb⟩

end Usable

end Response

end
end KPZ
