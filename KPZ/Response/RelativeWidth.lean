module

public import KPZ.Response.AngularContraction

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

private theorem width_between_integers {n : ℕ} {t : ℝ≥0} (hn : 1 ≤ n)
    (h₁ : (n:ℝ≥0) ≤ t) (h₂ : (t:ℝ) ≤ 2*n) :
    beta t ≤ 2*beta n ∧ spatialWidth t ≤ 2*spatialWidth n := by
  have hn' : 0 < (n:ℝ≥0) := by positivity
  have ht := NNReal.coe_pos.mpr (hn'.trans_le h₁)
  have hb := beta_ratio hn' h₁
  have hw := (spatialWidth_ratio hn' h₁).1
  rw [NNReal.coe_natCast,div_le_div_iff₀ ht (beta_pos t)] at hb
  rw [NNReal.coe_natCast,div_le_div_iff₀ ht (spatialWidth_pos (hn'.trans_le h₁))] at hw
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    linarith [mul_le_mul_of_nonneg_left h₂ (beta_pos n).le]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    linarith [mul_le_mul_of_nonneg_left h₂ (spatialWidth_pos hn').le]

theorem JointLimits.width_comparison {V D : ℝ≥0} (h : JointLimits V D)
    (hV : 0 < V) (hD : 0 < D) (hg : BetaGrowth) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ᶠ t : ℝ≥0 in atTop,
      beta t^2 ≤ K * spatialWidth t ∧ spatialWidth t ≤ L * beta t^2 := by
  obtain ⟨K,hK,hk⟩ := h.width_lower hV hD hg
  obtain ⟨L,hL,hl⟩ := h.width_upper hV
  have ht : Tendsto (fun t : ℝ≥0 => ⌊(t:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨4*K,2*L,by positivity,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1),ht.eventually hk,ht.eventually hl]
    with t hn h₁ h₂
  let n := ⌊(t:ℝ)⌋₊
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ≥0) := by positivity
  have h₃ : (n:ℝ≥0) ≤ t := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_natCast]
    exact Nat.floor_le t.coe_nonneg)
  have h₄ : (t:ℝ) ≤ 2*n := by
    have h₀ : (t:ℝ) < n+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨hb,hw⟩ := width_between_integers hn h₃ h₄
  constructor
  · apply (pow_le_pow_left₀ (beta_pos t).le hb 2).trans
    rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left (spatialWidth_mono hp h₃) hK.le)) (by norm_num)
  · apply hw.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₂.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (beta_pos _).le (beta_mono hp h₃) 2)
        hL.le)) (by norm_num)

/-- The lower estimate on `W(t)/W(s)` in (stscales), expressed using the reciprocal ratios. -/
def RelativeWidthGrowth : Prop :=
  ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ t : ℝ≥0, s ≤ t →
    c * ((t:ℝ)/s)^η * (beta t / spatialWidth t) ≤ beta s / spatialWidth s

theorem JointLimits.relative_width {V D : ℝ≥0} (h : JointLimits V D)
    (hV : 0 < V) (hD : 0 < D) (hg : BetaGrowth) : RelativeWidthGrowth := by
  obtain ⟨K,L,hK,hL,hw⟩ := h.width_comparison hV hD hg
  obtain ⟨T,hT⟩ := eventually_atTop.mp hw
  obtain ⟨c,η,hc,hη,he⟩ := hg
  refine ⟨c/(K*L),η,by positivity,hη,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 1] with s hs hs' t hst
  have h₁ := zero_lt_one.trans_le hs'
  have h₂ := h₁.trans_le hst
  have ht := beta_pos t
  have hb := beta_pos s
  have hu : beta t / spatialWidth t ≤ K / beta t := by
    rw [div_le_div_iff₀ (spatialWidth_pos h₂) ht,← sq]
    exact (hT t (hs.trans hst)).1
  calc
    _ ≤ c/(K*L) * ((t:ℝ)/s)^η * (K/beta t) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (c * ((t:ℝ)/s)^η) / (L*beta t) := by field_simp
    _ ≤ (beta t/beta s) / (L*beta t) := div_le_div_of_nonneg_right (he s t hs' hst) (by positivity)
    _ = 1 / (L*beta s) := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (spatialWidth_pos h₁),one_mul]
      exact (hT s hs).2.trans_eq (by ring)

end Response

end
end KPZ
