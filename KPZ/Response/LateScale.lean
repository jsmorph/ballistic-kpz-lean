module

public import KPZ.Response.LateCut
public import KPZ.Response.LateMeeting
public import KPZ.Response.CommonTerminal
public import KPZ.Gain.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Coordinates Annulus Comparison.Endpoint

variable {n N : ℝ≥0} {a b d D A p ζ C : ℝ}

theorem horizon (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    ∀ᶠ n : ℝ≥0 in atTop, n ≤ n^(1+ζ) ∧ (n:ℝ) ≤ ((n^(1+ζ):ℝ≥0):ℝ)/3 ∧
      ((n^(1+ζ):ℝ≥0):ℝ) ≤ (n:ℝ)^2 := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [eventually_ge_atTop 1,((tendsto_rpow_atTop hζ).comp ht).eventually_ge_atTop 3]
    with n hn hz
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [NNReal.coe_rpow,← NNReal.coe_le_coe,NNReal.coe_rpow]
  refine ⟨by simpa using rpow_le_rpow_of_exponent_le hn₁ (show 1 ≤ 1+ζ by linarith),?_,?_⟩
  · rw [rpow_add (zero_lt_one.trans_le hn₁),rpow_one]
    change 3 ≤ (n:ℝ)^ζ at hz
    linarith only [mul_le_mul_of_nonneg_left hz n.coe_nonneg]
  · rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_le hn₁ (by linarith)

theorem spatial (hn : 1 ≤ (n:ℝ)) (ha : a ≤ b) (hb : b ≤ 1)
    (hA : 1+34*A ≤ (n:ℝ)^b) (h : 1 ≤ A) :
    ⌊(n:ℝ)^a*spatialWidth n⌋₊ ≤ ⌊(n:ℝ)^2⌋₊ ∧
    (⌊(n:ℝ)^a*spatialWidth n⌋₊:ℝ) + A*spatialWidth n ≤
      2*((n:ℝ)^b)^(1:ℝ)*spatialWidth n := by
  have hw := (spatialWidth_pos (NNReal.coe_pos.mp (zero_lt_one.trans_le hn))).le
  have h₁ := rpow_le_rpow_of_exponent_le hn ha
  have h₂ := rpow_le_rpow_of_exponent_le hn hb
  rw [rpow_one] at h₂ ⊢
  constructor
  · apply Nat.floor_mono
    rw [sq]
    exact mul_le_mul (h₁.trans h₂) (spatialWidth_le n) hw n.coe_nonneg
  refine (add_le_add (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^a*spatialWidth n)) le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hA,h,h₁]) hw

theorem failure_small (hn : 1 ≤ (n:ℝ)) (hd : d ≤ 1) :
    Annulus.failure n ≤ (n:ℝ)^(-d) := by
  unfold Annulus.failure small
  rw [inv_pow,inv_pow,← pow_mul,← pow_mul,rpow_neg n.coe_nonneg]
  exact (inv_le_inv₀ (by positivity) (rpow_pos_of_pos (zero_lt_one.trans_le hn) _)).mpr
    (by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hn (by norm_num; linarith))

theorem budget (hn : 1 ≤ (n:ℝ)) (hb : 0 < b) (hp : 0 < p) {L : ℝ} (hL : L ≤ beta n) :
    4*(C*beta n*((n:ℝ)^b)^p)+L ≤ (4*C+1)*beta n*((n:ℝ)^b)^p := by
  have hh := one_le_rpow (one_le_rpow hn hb.le) hp.le
  linarith only [hL,mul_le_mul_of_nonneg_left hh (beta_pos n).le]

theorem quiet_rates (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    ∃ b d C : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < d ∧ d ≤ 1 ∧ 0 < C ∧
      ∀ᶠ n : ℝ≥0 in atTop, ∀ a ≤ b, ∀ L ≤ beta n,
        Except law (C*(n:ℝ)^(-d))
          (Quiet n (n^(1+ζ)) ⌊(n:ℝ)^a*spatialWidth n⌋₊ L) := by
  have hκ : 0 < ζ/(2+2*ζ) := by positivity
  have hκ' : ζ/(2+2*ζ) < 1/2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨P,s,hP,hs,hb⟩ := both_rare angular_contraction beta_growth Centered.tail
    superlinear_loss beta_upper_growth hκ hκ'
  let d := min s 1
  have hd : 0 < d := lt_min hs zero_lt_one
  have hd' : d ≤ 1 := min_le_right _ _
  obtain ⟨T,hT⟩ := eventually_atTop.mp hb
  obtain ⟨D,p,hD,hp,hm⟩ := global_motion
  obtain ⟨C,q,δ,hC,hq,hδ,hw⟩ := window_bounds angular_contraction Centered.tail beta_growth
    (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨b,hb,hb',he⟩ := extra_budget (C := 4*C+1) beta_growth hζ hq (lt_min hδ zero_lt_one)
  have hb₁ := hb'.trans (min_le_right _ _)
  refine ⟨b,d,P+1+1,hb,hb₁,hd,hd',by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T,horizon hζ hζ',he,hw,
    amplitude_small hD hp hb,motion_failure hD,Truncation.scale_tendsto.eventually_ge_atTop 1,
    rare_motion hb 0 d C] with n hn hn' hN he hw hA hm' hY hr a ha L hL
  let N := n^(1+ζ)
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have ht : n ≤ N := hN.1
  have h₁ := hT N (hn'.trans ht)
  have h₂ := hw _ (one_le_rpow hn₁ hb.le)
    (rpow_le_rpow_of_exponent_le hn₁ (hb'.trans (min_le_left _ _)))
  obtain ⟨hA,hA'⟩ := hA N hN.2.2
  obtain ⟨hR,hR'⟩ := spatial hn₁ ha hb₁ hA' hA
  have h₃ := hm (fixed n N) (by
    unfold fixed
    exact ((Set.countable_singleton _).insert _).insert _) (by simp [fixed])
    N (hn.trans ht) (by simp [fixed]) _ hY ⌊(n:ℝ)^a*spatialWidth n⌋₊
  have h₄ := quiet hn hN.2.1 hR' (zero_le_one.trans hA) hL
    ((budget hn₁ hb hq hL).trans he) h₁ h₂ h₃
  rw [rpow_zero,mul_one] at hr
  apply h₄.trans
  rw [add_mul (P+1),add_mul P,one_mul]
  refine add_le_add (add_le_add ?_ hr) ?_
  · apply mul_le_mul_of_nonneg_left _ hP.le
    exact (rpow_le_rpow_of_nonpos hn₀ (NNReal.coe_le_coe.mpr ht) (neg_nonpos.mpr hs.le)).trans
      (rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (min_le_left _ _)))
  · refine le_trans ?_ (hm'.trans (failure_small hn₁ hd'))
    have hD' := zero_lt_one.trans_le hD
    gcongr

end Late

end Response

end
end KPZ
