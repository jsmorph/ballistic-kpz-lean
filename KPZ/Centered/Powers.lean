module

public import KPZ.Centered.Cone

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

/-- The time partition uses about level^a subintervals.  We reserve eight
powers of the auxiliary factor level^(a²/8) for the resampling estimate. -/
structure Powers (q p₀ δ : ℝ) where
  a : ℝ
  ε : ℝ
  p : ℝ
  d : ℝ
  pos : 0 < a
  small : a ≤ 1/8
  delta : a ≤ δ
  growth : ∀ᶠ w : ℝ in atTop, ∀ s t : ℝ≥0, 1 ≤ s → (t:ℝ) = w*s →
    w^(8*a)*beta s ≤ beta t
  eps : 0 < ε
  eps_le : ε ≤ a/2
  base : 1 ≤ q
  upper : 4*ε ≤ a^2/8
  absolute : 3*ε*q ≤ a^2/8
  exponent : 1 ≤ p
  mesh : p₀ ≤ p
  tail : q+1/ε ≤ p
  slack : 0 < d
  limit : d ≤ ε
  unit : 4*d*p ≤ a^2/8

variable {q p₀ δ : ℝ}

theorem powers_exist (hg : BetaGrowth) (hq : 1 ≤ q) (hδ : 0 < δ) :
    Nonempty (Powers q p₀ δ) := by
  obtain ⟨c,η,hc,hη,hg⟩ := hg
  let a := min (min (η/16) (1/8)) δ
  have ha : 0 < a := by unfold a; positivity
  have hη' : a ≤ η/16 := (min_le_left _ _).trans (min_le_left _ _)
  have ha' : a ≤ 1/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hq' := zero_lt_one.trans_le hq
  let ε := min (min (a/2) (a^2/8/4)) (a^2/8/(3*q))
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ a^2/8/4 := (min_le_left _ _).trans (min_le_right _ _)
  have h₂ : ε ≤ a^2/8/(3*q) := min_le_right _ _
  rw [le_div_iff₀ (by positivity : 0 < 3*q)] at h₂
  let p := max (max 1 p₀) (q+1/ε)
  have hp : 1 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
  have hp' := zero_lt_one.trans_le hp
  let d := min ε (a^2/8/(4*p))
  have hd : d ≤ a^2/8/(4*p) := min_le_right _ _
  rw [le_div_iff₀ (by positivity : 0 < 4*p)] at hd
  refine ⟨⟨a,ε,p,d,ha,ha',min_le_right _ _,?_,hε,(min_le_left _ _).trans (min_le_left _ _),
    hq,by linarith only [h₁],by linarith only [h₂],hp,(le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _,by unfold d; positivity,min_le_left _ _,by linarith only [hd]⟩⟩
  have he := (tendsto_rpow_atTop (show 0 < η-8*a by linarith)).eventually_ge_atTop (1/c)
  filter_upwards [he,eventually_ge_atTop 1] with w hw hw' s t hs he
  have hs' := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  have hst : s ≤ t := NNReal.coe_le_coe.mp (he.ge.trans' (le_mul_of_one_le_left hs'.le hw'))
  have h := hg s t hs hst
  rw [he,mul_div_cancel_right₀ _ hs'.ne',le_div_iff₀ (beta_pos s)] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (beta_pos s).le) h
  have hw₀ := zero_lt_one.trans_le hw'
  rw [rpow_sub hw₀,div_le_div_iff₀ hc (by positivity)] at hw
  linarith only [hw]

namespace Powers

variable (P : Powers q p₀ δ)

def gain (L : ℝ) := L^(P.a^2/8)

def count (L : ℝ) := ⌈L^P.a⌉₊

def test (L u : ℝ) := L^P.d*u

theorem gain_atTop : Tendsto P.gain atTop atTop :=
  tendsto_rpow_atTop (by have := P.pos;positivity)

theorem gain_one {L : ℝ} (hL : 1 ≤ L) : 1 ≤ P.gain L :=
  one_le_rpow hL (by positivity)

theorem gain_pow {L : ℝ} (hL : 1 ≤ L) : P.gain L ^ 2 ≤ L^P.a := by
  rw [gain,← rpow_two,← rpow_mul (zero_le_one.trans hL)]
  exact rpow_le_rpow_of_exponent_le hL (by nlinarith [P.pos,P.small])

theorem count_atTop : Tendsto P.count atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_rpow_atTop P.pos)


theorem count_bounds : ∀ᶠ L : ℝ in atTop,
    2 ≤ P.count L ∧ (P.count L:ℝ) ≤ L^(2*P.a) := by
  filter_upwards [P.count_atTop.eventually_ge_atTop 2,
    (tendsto_rpow_atTop P.pos).eventually_ge_atTop 2,eventually_gt_atTop 0] with L hn hl hL
  refine ⟨hn,(Nat.ceil_lt_add_one (by positivity : 0 ≤ L^P.a)).le.trans ?_⟩
  rw [mul_comm 2, rpow_mul hL.le,rpow_two]
  nlinarith

theorem count_growth : ∀ᶠ L : ℝ in atTop, ∀ s t : ℝ≥0, 1 ≤ s → t = P.count L*s →
    P.gain L ^ 8 * beta s ≤ beta t := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp P.count_atTop
  filter_upwards [h.eventually P.growth,eventually_ge_atTop 1] with L he hL s t hs ht
  have hh := he s t hs (by rw [ht,NNReal.coe_mul,NNReal.coe_natCast];rfl)
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_right _ (beta_pos s).le
  refine le_trans ?_ (rpow_le_rpow (by positivity : 0 ≤ L^P.a)
    (Nat.le_ceil _) (by have := P.pos;positivity))
  rw [gain,← rpow_natCast,← rpow_mul (zero_le_one.trans hL),← rpow_mul (zero_le_one.trans hL)]
  exact rpow_le_rpow_of_exponent_le hL (by norm_num; nlinarith [sq_nonneg P.a])

theorem beta_large : ∀ᶠ t : ℝ≥0 in atTop, (t:ℝ)^(8*P.a) ≤ beta t := by
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually P.growth] with t h
  exact (le_mul_of_one_le_right (by positivity) (beta_one_le 1)).trans
    (h 1 t le_rfl (by rw [NNReal.coe_one,mul_one];rfl))

end Powers

end
end KPZ.Centered
