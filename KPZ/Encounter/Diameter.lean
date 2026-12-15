module

public import KPZ.Encounter.Cut
public import KPZ.Response.PanelPowers

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration Fields Real
open Response.Diameter

variable {J : Prizes} {a N : ℝ≥0} {A W κ : ℝ}

def Narrow (J : Prizes) (a N : ℝ≥0) (A W : ℝ) (ξ : Timeline) :=
  ∀ x y : ℤ, Eligible J a N A x ξ → Eligible J a N A y ξ → |(x:ℝ)-y| ≤ W

theorem narrow_measurable (J : Prizes) (a N : ℝ≥0) (A W : ℝ) :
    MeasurableSet {ξ | Narrow J a N A W ξ} := by
  simp only [Narrow,Set.ofPred_forall,imp_iff_or_not,Set.ofPred_or]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    ((MeasurableSet.const _).union (eligible_measurable _ _ _ _ _).compl).union
      (eligible_measurable _ _ _ _ _).compl

theorem from_spread {R : ℕ} (h : (R:ℝ) ≤ W) :
    process.real {ξ | ¬Narrow J a N A W ξ} ≤ process.real (spread J a N A R) := by
  refine measureReal_mono ?_
  intro ξ hn
  change ¬Narrow J a N A W ξ at hn
  unfold Narrow at hn
  push Not at hn
  obtain ⟨x,y,hx,hy,hh⟩ := hn
  refine ⟨x,y,hx,hy,?_⟩
  rw [← Nat.cast_lt (α := ℝ),cast_abs_int,Int.cast_sub]
  exact h.trans_lt hh

/-- At a prescribed interior cut, all sites admitting a continuation
within the smaller-scale slack have polynomially small diameter in
units of the full width, outside an event of polynomially small probability. -/
theorem diameter (ha : AngularContraction) (hg : BetaGrowth)
    (hc : Fields.CenteredTail) (hs : SuperlinearLoss) (hκ : 0 < κ) (hκ' : κ < 1/2) :
    ∃ C δ σ ε : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1/2 ∧ 0 < σ ∧ 0 < ε ∧
      ∀ᶠ N : ℝ≥0 in atTop, ∀ a : ℝ≥0, N^(1-δ) ≤ a → a+N^(1-δ) ≤ N →
      ∀ A : ℝ, 2*A+1 ≤ beta (N^(1-κ)) →
      ∀ J : Prizes, Supported J ((N:ℝ)^ε*spatialWidth N) →
      process.real {ξ | ¬Narrow J a N A (C*(N:ℝ)^(-σ)*spatialWidth N) ξ} ≤
        C*(N:ℝ)^(-σ) := by
  obtain ⟨H,q,d,γ,K,hH,hq,hd,hγ,_,h⟩ := cut_estimate ha hg hc hs
  obtain ⟨c,η,hc,hη,hg⟩ := hg
  obtain ⟨α,δ,σ,ε,hα,hδ,hσ,hε,hδ',hj,hk,hσ',hη',he,he'⟩ :=
    exponents hκ hκ' hq hd hγ hη
  obtain ⟨m,hm⟩ := exists_nat_ge (6/ε)
  rw [div_le_iff₀' hε] at hm
  obtain ⟨C,hC,hh⟩ := h m
  obtain ⟨T,hT⟩ := eventually_atTop.mp hh
  let M := C+70/c
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,δ,σ,ε,hM,hδ,hδ',hσ,hε,?_⟩
  filter_upwards [eventually_ge_atTop 1,power_large hδ 4,power_large hδ T,
    power_large (mul_pos hδ hη) (2/c),parameter_bounds hH hq hε hσ he K]
    with N hN hX h₁ h₂ h₃ a hSa hNa A hA₀ J hJ
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hX₁ : 1 ≤ (N:ℝ)^δ := by linarith only [hX]
  have hY := rpow_pos_of_pos hn' σ
  have hYX := rpow_le_rpow_of_exponent_le hn hσ'
  have hU := one_le_rpow hn hε.le
  have hD := one_le_mul_of_one_le_of_one_le hH
    (one_le_rpow hU (zero_le_one.trans hq))
  obtain ⟨hS,hr,_⟩ := Diameter.block_time hN hδ' hX
  obtain ⟨n,hp,hj',t,hEq,ht⟩ := choose_panels hN hX hα hγ hj hk
  have hT₀ : 1 ≤ N^(1-κ) := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_one,NNReal.coe_rpow]
    exact one_le_rpow hn (by linarith only [hκ']))
  have hT' : T ≤ t := NNReal.coe_le_coe.mp (h₁.trans
    ((le_mul_of_one_le_right (zero_le_one.trans hX₁)
      (by exact_mod_cast hT₀ : 1 ≤ (↑(N^(1-κ)):ℝ))).trans ht))
  rw [rpow_mul hn'.le,div_le_iff₀' hc] at h₂
  have hA := (slack_bound hT₀ ht hc hη hX₁ h₂ hg).2
  obtain ⟨hu,hm'⟩ := size_of_parameter hN hδ' hd he' m hm
  have hb := hT _ hT' hp hEq hSa hNa (hA₀.trans hA) hX hr hj' hU hu h₃.1
    (h₃.2.trans hYX) hm' J hJ
  have hY₂ : ((N:ℝ)^σ)^2 ≤ ((N:ℝ)/↑(N^(1-δ)))^η := by
    rw [hr,← rpow_mul hn'.le,← rpow_mul_natCast hn'.le]
    exact rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [hη'])
  have hSN := (le_add_of_nonneg_left a.coe_nonneg).trans hNa
  have hw := width_bound hS hSN hc hY hD h₃.2 hY₂ (hg _ _ hS hSN)
  rw [rpow_neg hn'.le,← div_eq_mul_inv]
  apply (from_spread (hw.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC.le) hY.le)
      (spatialWidth_pos (zero_lt_one.trans_le hN)).le))).trans
  exact hb.trans ((div_le_div_of_nonneg_left hC.le hY hYX).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hY.le))

end
end KPZ.Encounter
