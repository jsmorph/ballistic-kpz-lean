module

public import KPZ.Fields.Direction

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {M t : ℝ≥0} {A α d c E F G : ℝ} {x y z : ℤ} {ω η ξ : Slice}

theorem direction_scale (ht : 0 < t) (y : ℤ) :
    maxSpeed * direction t y = |(y : ℝ)| / t := by
  rw [direction]
  have h := maxSpeed_pos
  field_simp

private theorem direction_difference (ht : 0 < t) (hM : 0 < M) (y z : ℤ) :
    |(M : ℝ)*(|(z : ℝ)-y|/↑(M*t)) - (↑M+1)*(|(z : ℝ)|/↑((M+1)*t))| ≤
      maxSpeed*direction t y := by
  have hp := NNReal.coe_pos.mpr ht
  have hm := NNReal.coe_pos.mpr hM
  rw [direction_scale ht,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,
    ← div_div,← div_div (|(z : ℝ)|)]
  have h₁ : (M : ℝ)*(|(z : ℝ)-y|/M/t) = |(z : ℝ)-y|/t := by field_simp
  have h₂ : (↑M+1)*(|(z : ℝ)|/(↑M+1)/t) = |(z : ℝ)|/t := by field_simp
  rw [h₁,h₂,← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  simpa using abs_abs_sub_abs_le_abs_sub ((z : ℝ)-y) z

private theorem earlier_source (ht : 0 < t) (hM : maxSpeed ≤ M)
    (hy : direction t y ≤ 1) : |(y : ℝ)| ≤ ↑(M*t) := by
  have h := (div_le_one (mul_pos maxSpeed_pos (NNReal.coe_pos.mpr ht))).mp hy
  rw [NNReal.coe_mul]
  exact h.trans (mul_le_mul_of_nonneg_right hM t.coe_nonneg)

theorem GapEstimate.shape (h : GapEstimate M A α d) (ht : 0 < t)
    (hM : maxSpeed ≤ M) (hy : direction t y ≤ 1)
    (hz : 2*A*(|(z : ℝ)|/↑((M+1)*t)) ≤ direction t y) :
    |(z : ℝ)| ≤ ↑((M+1)*t)/2 ∧ |(y : ℝ)| ≤ ↑(M*t) ∧ |(z : ℝ)-y| ≤ ↑(M*t)/2 ∧
    (1+α)*shapeCost ((M+1)*t) 0 z - (1-α)*shapeCost (M*t) y z +
      α*shapeCost (M*t) 0 y ≤ d/2 * radialCost t y := by
  have hM' := NNReal.coe_pos.mp (maxSpeed_pos.trans_le hM)
  have hm := NNReal.coe_pos.mpr hM'
  have hp := NNReal.coe_pos.mpr ht
  obtain ⟨h₁,h₂,h₃⟩ := h _ _ _ (by positivity) (by positivity)
    (direction_nonneg _ _) hy hz (direction_difference ht hM' y z)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ↑((M+1)*t))] at h₁
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ↑(M*t))] at h₂
  refine ⟨by linarith only [h₁],earlier_source ht hM hy,by linarith only [h₂],?_⟩
  rw [direction_scale ht,div_right_comm,div_div] at h₃
  simp only [shapeCost,Int.cast_zero,sub_zero,radialCost]
  rw [← loss_abs ((z : ℝ)/↑((M+1)*t)),← loss_abs (((z : ℝ)-y)/↑(M*t)),
    ← loss_abs ((y : ℝ)/↑(M*t))]
  simp only [abs_div,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,
    abs_of_pos (mul_pos hm hp),abs_of_pos (mul_pos (add_pos hm one_pos) hp)] at h₃ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₃ hp.le]

private theorem close_radius {s : ℝ≥0} (ht : 0 < t) (hs : 0 < s)
    (hw : 4*A*maxSpeed*angularWidth s ≤ angularWidth t)
    (hz : direction t y ≤ 2*A*(|(z : ℝ)|/s)) :
    radius t y ≤ radius s z / 2 := by
  rw [radius_eq,radius_eq,div_right_comm,div_div,
    div_le_div_iff₀ (angularWidth_pos ht)
      (mul_pos (by norm_num : (0:ℝ) < 2) (angularWidth_pos hs))]
  rw [← direction_scale hs] at hz
  linarith only [mul_le_mul_of_nonneg_right hz (angularWidth_pos hs).le,
    mul_le_mul_of_nonneg_left hw (direction_nonneg s z)]

theorem radius_nonneg (t : ℝ≥0) (y : ℤ) : 0 ≤ radius t y := by
  rw [radius]
  exact div_nonneg (abs_nonneg _) (mul_nonneg maxSpeed_pos.le
    (mul_nonneg t.coe_nonneg (width_mem
      (div_nonneg (beta_pos _).le t.coe_nonneg)).1))

theorem Slab.radius_pair_slack {r : ℝ} (h : Slab t c α E ω) (hm : Slab (M*t) c α F η)
    (hb : Slab ((M+1)*t) c α G ξ) (ht : 0 < t)
    (hM : maxSpeed ≤ M) (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hy : passageScore 0 y ω ≠ ⊥)
    (hQ : Q0 t 0 y ω + Q0 (M*t) y z η ≤ Q0 ((M+1)*t) 0 z ξ + r)
    {D : ℝ} (hD : 0 ≤ D) (hsum : E + F + G + r ≤ D * beta t) :
    radius t y ≤ radius ((M+1)*t) z / 2 + (1 + 2*D/lowerFactor c) := by
  have hd := lowerFactor_pos hc
  rcases le_or_gt (direction t y) (2*A*(|(z : ℝ)|/↑((M+1)*t))) with hz|hz
  · exact (close_radius ht (by positivity) hw hz).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hv,hl⟩ := h.lower ht hc hα hE hy
  obtain ⟨hz',hy',hf,hg⟩ := hgap.shape ht hM hv hz.le
  have h₁ := (abs_le.mp (AccuratePair.iff.mp (hb.2.2.origin hz')).2).2
  have h₂ := (abs_le.mp (AccuratePair.iff.mp (hm.2.2 y z hy' hf)).2).1
  have h₃ : radialCost t y / beta t ≤ 2*D / lowerFactor c := by
    rw [div_le_div_iff₀ (beta_pos _) hd]
    linarith only [h₁,h₂,hg,hl,hQ,hsum]
  exact (radial_linear ht hv).trans (le_add_of_nonneg_of_le
    (div_nonneg (radius_nonneg _ _) zero_le_two) (add_le_add le_rfl h₃))

theorem Slab.radius_pair (h : Slab t c α E ω) (hm : Slab (M*t) c α F η)
    (hb : Slab ((M+1)*t) c α G ξ) (ht : 0 < t)
    (hM : maxSpeed ≤ M) (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hy : passageScore 0 y ω ≠ ⊥)
    (hQ : Q0 ((M+1)*t) 0 z ξ = Q0 t 0 y ω + Q0 (M*t) y z η)
    {D : ℝ} (hD : 0 ≤ D) (hsum : E + F + G ≤ D * beta t) :
    radius t y ≤ radius ((M+1)*t) z / 2 + (1 + 2*D/lowerFactor c) := by
  exact h.radius_pair_slack hm hb ht hM hc hα hE hgap hw hy (r := 0)
    (by rw [hQ,add_zero]) hD (by simpa using hsum)

theorem large_cut (ha : AngularContraction) (hg : SuperlinearLoss) (hc : 0 < c) :
    ∃ M : ℝ≥0, maxSpeed ≤ M ∧ ∃ A α : ℝ, 0 < α ∧ α ≤ 1/2 ∧
      GapEstimate M A α (lowerFactor c) ∧
      ∀ᶠ t : ℝ≥0 in atTop, 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t := by
  obtain ⟨A,hA,hg⟩ := gap_estimate hg (lowerFactor_pos hc)
  obtain ⟨r,hr,hr',h⟩ := ha.geometric
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul (4*A*maxSpeed*2)
  rw [mul_zero] at he
  have hh := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,hk,hk'⟩ := ((hh.eventually_ge_atTop (8*maxSpeed)).and
    (he.eventually (gt_mem_nhds zero_lt_one))).exists
  let M : ℝ≥0 := 2^k
  have hM : 8*maxSpeed ≤ M := by simpa [M] using hk
  obtain ⟨α,hα,hα',hg⟩ := hg _ hM
  refine ⟨M,by linarith [maxSpeed_pos],A,α,hα,hα',hg,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht
  have hm : dyadic t k ≤ (M+1)*t :=
    mul_le_mul_of_nonneg_right (show M ≤ M+1 by simp) ht.le
  have h₁ := (angularWidth_antitone (ht.trans_le (le_dyadic t k)) hm).trans (h k).1
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by linarith : 0 ≤ 4*A) maxSpeed_pos.le)
  linarith only [h₂,mul_le_mul_of_nonneg_right hk'.le (angularWidth_pos ht).le]

end
end KPZ.Fields
