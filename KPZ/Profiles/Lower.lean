module

public import KPZ.Profiles.Cover

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

theorem scale (ha : 0 < a) (hp : 0 < p) (D C : ℝ) (hq : 0 < q) :
    ∃ u L : ℝ, 1 ≤ u ∧ 1 ≤ L ∧ (4*D*L+3)*(C*exp (-u)) ≤ p/2 ∧
      ∀ t s : ℝ≥0, 1 ≤ t → t ≤ s → (s:ℝ) = L*t → C*beta t*u^q ≤ a/2*beta s := by
  obtain ⟨b,η,hb,hη,hg⟩ := beta_growth
  let r := (q+1)/η
  have ht := ((((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r 1
    zero_lt_one).const_mul (4*D)).add
    (tendsto_exp_neg_atTop_nhds_zero.const_mul 3))).mul_const C
  simp only [neg_mul,one_mul,mul_zero,add_zero,zero_mul] at ht
  obtain ⟨u,hu,hu',he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (C/(a/2*b))).and (ht.eventually (gt_mem_nhds (half_pos hp))))).exists
  have hup : 0 < u := zero_lt_one.trans_le hu
  refine ⟨u,u^r,hu,one_le_rpow hu (by unfold r; positivity),?_,fun t s ht hts hs => ?_⟩
  · change (4*D*(u^r*exp (-u))+3*exp (-u))*C < p/2 at he
    linarith only [he]
  have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have hg' := (le_div_iff₀ (beta_pos t)).mp (hg t s ht hts)
  rw [hs,mul_div_cancel_right₀ _ ht'.ne',← Real.rpow_mul hup.le,show r*η = q+1 from
    div_mul_cancel₀ _ hη.ne',rpow_add_one hup.ne'] at hg'
  have hc := (div_le_iff₀ (by positivity)).mp hu'
  have hβ := beta_pos t
  linarith only [mul_le_mul_of_nonneg_left hg' ha.le,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ beta t*u^q by positivity)]

theorem recover (hD : 0 < D) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    {e z : ℝ} (he : (4*D*L+3)*e ≤ p/2)
    (h : p ≤ (4*D*L+3)*((2*D*L+1)*z/(a/2*b) + e)) :
    p/2/(4*D*L+3)/(2*D*L+1)*(a/2)*b ≤ z := by
  have h' : p/2/(4*D*L+3) ≤ (2*D*L+1)*z/(a/2*b) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,h]
  rw [mul_assoc,div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
  exact (le_div_iff₀ (by positivity)).mp h'

/-- The mean absolute increment at a separation comparable to the pressure width
has a uniform positive lower bound in pressure units. -/
theorem lower (hρ : StationarySlopes ρ) (hu : BetaUpperGrowth) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ m : ℕ, 0 < m →
      spatialWidth t ≤ 2*m → (m:ℝ) ≤ 2*spatialWidth t → c₀*beta t ≤ c ρ m := by
  obtain ⟨D,a,p,hD,ha,hp,hg⟩ := tall_probability hρ hu
  obtain ⟨C,q,hC,hq,he⟩ := profile_tail hρ angular_contraction Centered.tail beta_growth
    superlinear_loss (by norm_num : (1:ℝ) ≤ 2) (le_refl (0:ℝ))
  obtain ⟨u,L,hu,hL,he',hs⟩ := scale ha hp D C hq
  have hL' := zero_lt_one.trans_le hL
  refine ⟨p/2/(4*D*L+3)/(2*D*L+1)*(a/2),by positivity,fun t ht m hm h₁ h₂ => ?_⟩
  let s := L.toNNReal*t
  have hs' : (s:ℝ) = L*t := by rw [show s = _ from rfl,NNReal.coe_mul,Real.coe_toNNReal _ hL'.le]
  have hts : t ≤ s := NNReal.coe_le_coe.mp
    (hs'.symm ▸ le_mul_of_one_le_left t.coe_nonneg hL)
  have ht' := zero_lt_one.trans_le ht
  have hw := Comparison.Motion.compare_width (ht'.trans_le hts) ht' hL hs'.le
  have h := he t ht u hu
  rw [rpow_zero,mul_one] at h
  exact recover hD hL' ha (beta_pos t) he' ((hg s (ht.trans hts)).trans
    (tall_cover hρ hD hL' ht' hts ha hw hm h₁ h₂ (hs t s ht hts hs') (by positivity) h))

end
end KPZ.Profiles
