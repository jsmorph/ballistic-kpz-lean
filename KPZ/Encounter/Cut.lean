module

public import KPZ.Encounter.Spread
public import KPZ.Response.SpreadRates

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration Fields Real
open Response.Diameter

variable {J : Prizes} {a t S N : ℝ≥0} {X D p γ C A : ℝ} {n L m : ℕ}

theorem single_cut (ht : 1 ≤ t) (htS : t ≤ S) (hn : 0 < n)
    (ha : S ≤ a) (hN : a+S ≤ N) (hA : 2*A+1 ≤ beta t/2)
    (hX : 4 ≤ X) (hX' : X ≤ N) (hr : (N:ℝ)/S = X) (hγ : γ ≤ 1)
    (hD : 10*((L:ℝ)+1) ≤ D) (hd : D ≤ X) (hm : (N:ℝ)^6 ≤ (n:ℝ)^m)
    (hj : X^8 ≤ (n:ℝ)^γ) (hp : 0 < p) (hC : 0 < C)
    (hs : (n:ℝ)^γ * spatialWidth S ≤ 4*n*spatialWidth t ∧
      (n:ℝ)^γ * beta S ≤ 4*n*beta t)
    (hJ : Supported J (D/2*spatialWidth N))
    (hc : process.real {ξ | ¬Controlled a N (D/2) ξ} ≤ C*N/(N:ℝ)^6)
    (hu : process.real {ξ | ¬Controlled S (N-a) (D/2) ξ} ≤ C*N/(N:ℝ)^6)
    (hf : ∀ R : ℕ, (L+1)*cellSize t ≤ R → ∀ z : ℤ,
      process.real (dividedPaths J a S N A (n*beta t) z R) ≤ Ramp.error t p n R L) :
    process.real (spread J a N A (7*span D S)) ≤ (22*(2*C)+7*localConstant p m L)/X := by
  have ht' := zero_lt_one.trans_le ht
  have hD' : 1 ≤ D := by linarith only [hD,Nat.cast_nonneg (α := ℝ) L]
  have hX₁ : 1 ≤ X := by linarith only [hX]
  have hX₀ := zero_lt_one.trans_le hX₁
  have hS₀ := ht'.trans_le htS
  have hSN := (le_add_of_nonneg_left a.coe_nonneg).trans hN
  have hA₁ : A ≤ beta t/2 := by linarith only [hA,beta_pos t]
  have hA' := hA₁.trans ((half_lt_self (beta_pos _)).le.trans (beta_mono ht' (htS.trans ha)))
  obtain ⟨he,hh⟩ := size_bound ht htS hD' hX hd hj hγ hn hs.1 hs.2
  have h₁ := local_error (ht.trans htS) hSN hD' (hd.trans hX') hX₀ hX' hn hm hp hh L
  have h₂ : 0 < localConstant p m L := by unfold localConstant; positivity
  apply le_trans _ (error_bound ((ht.trans htS).trans hSN) hD' (hd.trans hX') hX₁ hX' hr h₂ (show 0 < 2*C by positivity))
  rw [mul_assoc 2 C, mul_div_assoc 2]
  exact spread_bound (hS₀.trans_le ha) hS₀ hN (zero_lt_one.trans_le hD') hA' he hJ hc hu
    fun z => (hf _ (tests_fit ht htS hD) z).trans h₁

theorem cut_estimate (ha : AngularContraction) (hg : BetaGrowth)
    (hc : Fields.CenteredTail) (hs : SuperlinearLoss) :
    ∃ H q δ γ K : ℝ, 1 ≤ H ∧ 1 ≤ q ∧ 0 < δ ∧ 0 < γ ∧ 0 < K ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ {n : ℕ} {S N a : ℝ≥0} {A u X : ℝ}, 0 < n → S = n*t → S ≤ a → a+S ≤ N →
      2*A+1 ≤ beta t/2 → 4 ≤ X → (N:ℝ)/S = X → X^8 ≤ (n:ℝ)^γ →
      1 ≤ u → u ≤ (S:ℝ)^δ → K ≤ H*u^q → H*u^q ≤ X → (N:ℝ)^6 ≤ u^m →
      ∀ J : Prizes, Supported J (u*spatialWidth N) →
      process.real (spread J a N A (7*span (H*u^q) S)) ≤ C/X := by
  obtain ⟨B,q,δ,hB,hq,hδ,h⟩ := control_tails ha hg hc hs
  let H := 2*B
  have hH : 1 ≤ H := by unfold H; linarith
  obtain ⟨γ,hγ,hγ',hs'⟩ := scale_gain ha
  obtain ⟨p,L,hp,hb⟩ := divided_paths ha hg (local_of_growth ha hc hg (by norm_num))
  refine ⟨H,q,δ,γ,10*((L:ℝ)+1),hH,hq,hδ,hγ,by positivity,?_⟩
  intro m
  obtain ⟨C,hC,hct⟩ := h m
  obtain ⟨T,hT⟩ := eventually_atTop.mp hct
  have he : 0 < localConstant p m L := by unfold localConstant; positivity
  refine ⟨22*(2*C)+7*localConstant p m L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 1,hs',hb]
    with t ht ht₁ hsc hb n S N a A u X hn hS hSa hN hA hX hr hj hu hu' hD hd hm J hJ
  have htS : t ≤ S := hS.symm ▸ le_mul_of_one_le_left t.coe_nonneg (by exact_mod_cast hn)
  have hs₁ := ht₁.trans htS
  have h₁ : 1 ≤ (S:ℝ) := by exact_mod_cast hs₁
  have h₂ := (le_add_of_nonneg_right S.coe_nonneg).trans hN
  have hN' := zero_lt_one.trans_le (h₁.trans (NNReal.coe_le_coe.mpr (hSa.trans h₂)))
  have hX' := hr.symm.trans_le (div_le_self N.coe_nonneg h₁)
  have hn' : u ≤ (n:ℝ) := by
    have h₃ : u ≤ u^q := (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hu hq)
    exact (((h₃.trans (le_mul_of_one_le_left
      (by positivity) hH)).trans hd).trans (le_self_pow₀
      (by linarith only [hX] : 1 ≤ X) (by decide : 8 ≠ 0))).trans
      (hj.trans ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
        hγ').trans_eq (rpow_one _)))
  have h₄ := hsc S htS
  rw [show (S:ℝ)/t = n by rw [hS,NNReal.coe_mul,NNReal.coe_natCast,
    mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr (zero_lt_one.trans_le ht₁)).ne']] at h₄
  have hdu : u ≤ H*u^q/2 := by
    have h₃ : u ≤ u^q := (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hu hq)
    unfold H
    linarith only [h₃,le_mul_of_one_le_left (zero_le_one.trans (hu.trans h₃)) hB]
  have hde : H*u^q/2 = B*u^q := by unfold H; ring
  refine single_cut ht₁ htS hn hSa hN hA hX hX' hr hγ' hD hd
    (hm.trans (pow_le_pow_left₀ (zero_le_one.trans hu) hn' m)) hj hp hC h₄
    (hJ.mono (mul_le_mul_of_nonneg_right hdu (spatialWidth_pos (zero_lt_one.trans_le
      (hs₁.trans (hSa.trans h₂)))).le)) ?_ ?_
    (fun R hR => hb hn (zero_lt_one.trans_le (hs₁.trans hSa)) hN hS hA hR J)
  · rw [hde]
    have hu₁ := hu'.trans (rpow_le_rpow S.coe_nonneg (NNReal.coe_le_coe.mpr hSa) hδ.le)
    apply (hT a ((ht.trans htS).trans hSa) u hu hu₁ N h₂).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm
  · rw [hde]
    have hs₂ : S ≤ N-a := le_tsub_of_add_le_left hN
    apply (hT S (ht.trans htS) u hu hu' (N-a) hs₂).trans
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr tsub_le_self) hC.le) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)

end
end KPZ.Encounter
