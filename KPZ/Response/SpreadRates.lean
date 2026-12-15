module

public import KPZ.Response.RampRates

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

variable {a t S N : ℝ≥0} {X D p γ C A : ℝ} {n L m : ℕ}

theorem centers_bound (hX : 1 ≤ X) (h : (N:ℝ)/S = X) : ((centers N S).card:ℝ) ≤ 7*X := by
  rw [centers,window_card,h]
  push_cast
  linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ 1+X),hX]

theorem error_bound (hN : 1 ≤ N) (hD : 1 ≤ D) (hd : D ≤ N) (hX : 1 ≤ X)
    (hX' : X ≤ N) (h : (N:ℝ)/S = X) (hp : 0 < p) (hC : 0 < C) :
    ((window 0 (span D N)).card+1:ℝ)*(C*N/(N:ℝ)^6) + (centers N S).card*(p/X^3) ≤
      (22*C+7*p)/X := by
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₁ := zero_lt_one.trans_le hN'
  have hx := zero_lt_one.trans_le hX
  have hw : ((window 0 (span D N)).card+1:ℝ) ≤ 22*(N:ℝ)^2 := by
    rw [window_card,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [one_le_pow₀ hN' (n := 2),span_square hN le_rfl hD hd]
  rw [add_div]
  refine add_le_add
    ((mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_)
    ((mul_le_mul_of_nonneg_right (centers_bound hX h) (by positivity)).trans ?_)
  · have h₂ : (N:ℝ)^3*X ≤ (N:ℝ)^6 := by
      apply (mul_le_mul_of_nonneg_left hX' (by positivity)).trans
      rw [← pow_succ]
      exact pow_le_pow_right₀ hN' (by decide)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ hC.le]
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide : 2 ≤ 3)) hp.le]

theorem single_cut (ht : 1 ≤ t) (htS : t ≤ S) (hn : 0 < n)
    (ha : S ≤ a) (hN : a+S ≤ N) (hA : A ≤ beta t/2)
    (hX : 4 ≤ X) (hX' : X ≤ N) (hr : (N:ℝ)/S = X) (hγ : γ ≤ 1)
    (hD : 10*((L:ℝ)+1) ≤ D) (hd : D ≤ X) (hm : (N:ℝ)^6 ≤ (n:ℝ)^m)
    (hj : X^8 ≤ (n:ℝ)^γ) (hp : 0 < p) (hC : 0 < C)
    (hs : (n:ℝ)^γ * spatialWidth S ≤ 4*n*spatialWidth t ∧
      (n:ℝ)^γ * beta S ≤ 4*n*beta t)
    (hc : process.real {ξ | ¬Controlled a N D ξ} ≤ C*N/(N:ℝ)^6)
    (hu : process.real {ξ | ¬Controlled S (N-a) D ξ} ≤ C*N/(N:ℝ)^6)
    (hf : ∀ R : ℕ, (L+1)*cellSize t ≤ R → ∀ z : ℤ,
      process.real (dividedPaths a S N A (n*beta t) z R) ≤ Ramp.error t p n R L) :
    process.real (spread a N A (7*span D S)) ≤ (22*C+7*localConstant p m L)/X := by
  have ht' := zero_lt_one.trans_le ht
  have hD' : 1 ≤ D := by linarith only [hD,Nat.cast_nonneg (α := ℝ) L]
  have hX₁ : 1 ≤ X := by linarith only [hX]
  have hX₀ := zero_lt_one.trans_le hX₁
  have hS₀ := ht'.trans_le htS
  have hSN := (le_add_of_nonneg_left a.coe_nonneg).trans hN
  have hA' := hA.trans ((half_lt_self (beta_pos _)).le.trans (beta_mono ht' (htS.trans ha)))
  obtain ⟨he,hh⟩ := size_bound ht htS hD' hX hd hj hγ hn hs.1 hs.2
  have h₁ := local_error (ht.trans htS) hSN hD' (hd.trans hX') hX₀ hX' hn hm hp hh L
  have h₂ : 0 < localConstant p m L := by unfold localConstant; positivity
  apply le_trans _ (error_bound ((ht.trans htS).trans hSN) hD' (hd.trans hX') hX₁ hX' hr h₂ hC)
  exact spread_bound (hS₀.trans_le ha) hS₀ hN (zero_lt_one.trans_le hD') hA' he hc hu
    fun z => (hf _ (tests_fit ht htS hD) z).trans h₁

theorem cut_estimate (ha : AngularContraction) (hg : BetaGrowth)
    (hc : Fields.CenteredTail) (hs : SuperlinearLoss) :
    ∃ H q δ γ K : ℝ, 1 ≤ H ∧ 1 ≤ q ∧ 0 < δ ∧ 0 < γ ∧ 0 < K ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ {n : ℕ} {S N a : ℝ≥0} {A u X : ℝ}, 0 < n → S = n*t → S ≤ a → a+S ≤ N →
      A ≤ beta t/2 → 4 ≤ X → (N:ℝ)/S = X → X^8 ≤ (n:ℝ)^γ →
      1 ≤ u → u ≤ (S:ℝ)^δ → K ≤ H*u^q → H*u^q ≤ X → (N:ℝ)^6 ≤ u^m →
      process.real (spread a N A (7*span (H*u^q) S)) ≤ C/X := by
  obtain ⟨H,q,δ,hH,hq,hδ,h⟩ := control_tails ha hg hc hs
  obtain ⟨γ,hγ,hγ',hs'⟩ := scale_gain ha
  obtain ⟨p,L,hp,hb⟩ := divided_paths ha hg (local_of_growth ha hc hg (by norm_num))
  refine ⟨H,q,δ,γ,10*((L:ℝ)+1),hH,hq,hδ,hγ,by positivity,?_⟩
  intro m
  obtain ⟨C,hC,hct⟩ := h m
  obtain ⟨T,hT⟩ := eventually_atTop.mp hct
  have he : 0 < localConstant p m L := by unfold localConstant; positivity
  refine ⟨22*C+7*localConstant p m L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 1,hs',hb]
    with t ht ht₁ hsc hb n S N a A u X hn hS hSa hN hA hX hr hj hu hu' hD hd hm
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
  refine single_cut ht₁ htS hn hSa hN hA hX hX' hr hγ' hD hd
    (hm.trans (pow_le_pow_left₀ (zero_le_one.trans hu) hn' m)) hj hp hC h₄ ?_ ?_
    (fun R hR => hb hn (zero_lt_one.trans_le (hs₁.trans hSa)) hN hS hA hR)
  · have hu₁ := hu'.trans (rpow_le_rpow S.coe_nonneg (NNReal.coe_le_coe.mpr hSa) hδ.le)
    apply (hT a ((ht.trans htS).trans hSa) u hu hu₁ N h₂).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm
  · have hs₂ : S ≤ N-a := le_tsub_of_add_le_left hN
    apply (hT S (ht.trans htS) u hu hu' (N-a) hs₂).trans
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr tsub_le_self) hC.le) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)

end Diameter

end Response

end
end KPZ
