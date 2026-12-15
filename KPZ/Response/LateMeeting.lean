module

public import KPZ.Response.LateRates

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

/-- The same pair of intervals works for all later readout times. -/
theorem both_rare (ha : AngularContraction) (hg : BetaGrowth)
    (hc : Fields.CenteredTail) (hs : SuperlinearLoss) (hu : BetaUpperGrowth)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/2) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ᶠ N : ℝ≥0 in atTop,
      process.real {ξ | ¬Both N (beta (N^(1-κ))) ξ} ≤ D*(N:ℝ)^(-d) := by
  have hk : LocalKernel 0.99 := local_of_growth ha hc hg (by norm_num)
  obtain ⟨C,σ,hC,hσ,hh⟩ := diameter ha hg hc hs hκ hκ'
  obtain ⟨d,q,c,hd,hq,hc',hf⟩ := fresh hg hu hk
  obtain ⟨γ,hγ,_,hb⟩ := scale_gain ha
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hf.and hb)
  let α := min σ 1 / 2
  let ε := α * γ / 2
  have hα : 0 < α := half_pos (lt_min hσ one_pos)
  have hα₁ : 2*α ≤ 1 := by unfold α; linarith only [min_le_right σ 1]
  have hασ : 2*α ≤ σ := by unfold α; linarith only [min_le_left σ 1]
  have hε : 0 < ε := half_pos (mul_pos hα hγ)
  obtain ⟨m,hm⟩ := exists_nat_ge (2/ε)
  rw [div_le_iff₀' hε] at hm
  obtain ⟨L,hL,hl⟩ := scores_tail hk.estimates_of_fixed m
  have hep := (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
    (polynomial_tail hα (half_pos hc') 2)
  refine ⟨2*(2*C+(2*(1+L)+21)),α,by positivity,hα,?_⟩
  filter_upwards [eventually_ge_atTop 1,hh,hl,hep,power_large hα (6*((4*T:ℝ≥0):ℝ)),
    power_large hα (48*C/d),power_large hε (384*q/c)]
    with N hN hdiam hl he ht hX hU
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  let X := (N:ℝ)^α
  let U := (N:ℝ)^ε
  have hx : 0 < X := rpow_pos_of_pos hn' α
  have hu' : 0 < U := rpow_pos_of_pos hn' ε
  obtain ⟨n,hn₁,hn₂,t,ht₀,ht₁,ht₂,hE,hR⟩ := Late.scale hN hα hα₁ ht
  obtain ⟨hf,hb⟩ := hT _ ht₁
  have hx₁ : X ≤ N :=
    (rpow_le_rpow_of_exponent_le hn (by linarith only [hα₁] : α ≤ 1)).trans_eq (rpow_one _)
  have hx₂ : X^2 ≤ (N:ℝ)^σ := by
    rw [sq,← rpow_add hn']
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hασ])
  have hu₁ : U^2 ≤ (n:ℝ)^γ := by
    unfold U ε
    rw [sq,← rpow_add hn',add_halves,rpow_mul hn'.le]
    exact rpow_le_rpow hx.le hn₁ hγ.le
  have hu₂ : (N:ℝ)^2 ≤ U^m := by
    unfold U
    rw [← rpow_mul_natCast hn'.le,← rpow_two]
    exact rpow_le_rpow_of_exponent_le hn hm
  rw [div_le_iff₀' hd] at hX
  rw [div_le_iff₀' hc'] at hU
  obtain ⟨hw,hn₃⟩ := Late.width ht₀ ht₂ hR hC hd hn₂ hX hx₂ (rpow_pos_of_pos hn' _)
  have hβ : beta (N^(1-κ)) ≤ beta N := by
    refine beta_mono (by positivity) ?_
    simpa using NNReal.rpow_le_rpow_of_exponent_le hN (show 1-κ ≤ 1 by linarith)
  have ht₃ := tilt hR hγ hc' (one_le_rpow hn hε.le) hu₁ hU hq hβ (hb N ht₂).2
  have h₁ := ht₃.trans (mul_le_mul_of_nonpos_left hn₁ (neg_nonpos.mpr (half_pos hc').le))
  have hp := merge_panels (zero_lt_one.trans_le hN) hx hx₁ hL hu₂
    ((exp_monotone h₁).trans he)
  simp only [rpow_neg hn'.le,← div_eq_mul_inv] at hdiam ⊢
  have h₂ := both_bound (zero_lt_one.trans_le hN) ht₀ hE (beta_pos (N^(1-κ))).le hw
    hf hd hq (fun b hb => hl b hb _ U hu') hdiam
  rw [add_assoc] at h₂
  rw [mul_div_assoc,add_div]
  apply h₂.trans
  refine mul_le_mul_of_nonneg_left (add_le_add hn₃ (le_trans ?_ hp)) (by norm_num)
  exact add_le_add le_rfl (le_mul_of_one_le_left (exp_pos _).le (by linarith only [hn]))

end Late

end Response

end
end KPZ
