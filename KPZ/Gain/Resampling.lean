module

public import KPZ.Gain.Parameters

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open Fields Calibration Range
open scoped NNReal

theorem resampling_bound : ResamplingBound := by
  intro a ha
  obtain ⟨C,hC,hq⟩ := selections
  obtain ⟨L,u,hL,hu,hs₁⟩ := small_changes (show 0 < a/4 by positivity)
  obtain ⟨B,ε,J,hB,hε,hJ,hA⟩ := row_parameters ha hC hL
  obtain ⟨δ,hδ,hrare⟩ := rare hε
  obtain ⟨N,_,α,hα,hα',hcode⟩ := codes hB hu hδ
  refine ⟨L,α,hL,hα,?_⟩
  intro d hd
  obtain ⟨D,v,hD,hv,hs₂⟩ := small_changes (show 0 < d/(2*J) by positivity)
  obtain ⟨M,hM,hshift⟩ := shift_parameters (D:=D) (C:=C) hB hJ hd
  have hm := hB.trans_le hM
  let _ : NeZero M := ⟨hm.ne'⟩
  refine ⟨M,hm,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  filter_upwards [hq,hcode,hs₁ n hn,hs₂ n hn,eventually_gt_atTop 0,
    (spatialWidth_tendsto beta_growth).eventually_ge_atTop 2]
      with s ht hcode h₁ h₂ hs hw k hk
  obtain ⟨q⟩ := ht n hn
  obtain ⟨K,_,_,_,P,hP,hc⟩ := cell_partition hw hB hM (Nat.mul_pos hn hB)
  obtain ⟨c⟩ := hcode hP
  rw [← Decoder.variance_across s (c.factory n) P.tag M]
  exact priced_estimate (μ:=c.μ n) (F:=c.costFn (M:=M))
    (Decoder.measurable_score _ _ _) (Decoder.score_memLp _ _ _) hα hα'
    c.mass (q.weight_nonneg P M) (q.weight_row P) hJ hL hD hv.le hA hshift
    (h₁ c) (h₂ c) (c.chance_sum q hP) (c.chance_one q hP)
    (c.chance_rows q hP hn hB hu.le hs hw hc hε hrare) hk

end
end KPZ.Gain
