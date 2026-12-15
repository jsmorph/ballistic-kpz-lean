module

public import KPZ.Offers.Budget

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Diameter

def Estimate (γ : ℝ) (m : ℕ) (C X : ℝ) (t : ℝ≥0) : Prop :=
  ∀ {n : ℕ} {S N a : ℝ≥0} {A : ℝ} {J : Prizes}, 0 < n → S = n*t →
    0 < a → a+S ≤ N → 0 ≤ A → A ≤ beta t/2 →
    X^8 ≤ (n:ℝ)^γ → (N:ℝ)/t ≤ X^m → (J.indices.card:ℝ) ≤ X^m →
    ∀ τ : ℝ, process.real (Failure J a N τ A (span X S)) ≤ C/X

theorem cut : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ X : ℝ, X₀ ≤ X → Estimate γ m C X t := by
  obtain ⟨γ,hγ,hγ',hsc⟩ := scale_gain angular_contraction
  have hk := local_of_growth angular_contraction Centered.tail beta_growth (by norm_num : (0.99:ℝ)<1)
  obtain ⟨D,hD,hu⟩ := Usable.usable_panels beta_growth hk
  obtain ⟨p,L,hp,hf⟩ := Force.available angular_contraction beta_growth hk hD
  refine ⟨γ,hγ,hγ',?_⟩
  intro m hm
  obtain ⟨C,hC,hs⟩ := single L hm
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (ready_failure m (2*m+1))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (polynomial_tail zero_lt_one zero_lt_one (2*m+2))
  refine ⟨1+9*(1+4*C/p)+88/p,max (max X₀ Y) (10*((L:ℝ)+1)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hsc,hu,hf]
    with t ht h₁ h₂ h₃ X hx n S N a A J hn hS ha hN hA hA' hj hNt hJ τ
  obtain ⟨h₄,hL⟩ := max_le_iff.mp hx
  have hX : 8 ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hX' : 1 ≤ X := by linarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' := zero_lt_one.trans_le ht
  have htS : t ≤ S := hS.symm ▸ le_mul_of_one_le_left t.coe_nonneg (by exact_mod_cast hn)
  have hsc' := h₁ S htS
  rw [show (S:ℝ)/t = n by rw [hS,NNReal.coe_mul,NNReal.coe_natCast,
    mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr ht').ne']] at hsc'
  obtain ⟨hh,hsize⟩ := size_bound ht htS hX' (by linarith : 4 ≤ X)
    le_rfl hj hγ' hn hsc'.1 hsc'.2
  have hx' : X^2 ≤ (n:ℝ) := (pow_le_pow_right₀ hX' (by decide : 2 ≤ 8)).trans
    (hj.trans ((rpow_le_rpow_of_exponent_le hn' hγ').trans_eq (rpow_one _)))
  have hxn : X ≤ (n:ℝ) := (le_self_pow₀ hX' (by decide : 2 ≠ 0)).trans hx'
  have hS' : 2*(t:ℝ) ≤ S := by
    rw [hS,NNReal.coe_mul,NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right (by linarith) t.coe_nonneg
  have he := hY n ((max_le_iff.mp h₄).2.trans hxn)
  rw [neg_one_mul,rpow_one] at he
  have hT := (div_le_div_of_nonneg_left N.coe_nonneg (NNReal.coe_pos.mpr ht')
    (NNReal.coe_le_coe.mpr htS)).trans hNt
  exact cut_bound τ hX ⟨ht',hn,hp,zero_lt_one.trans_le hX',hC,hx',
    grid_size hX hn hsize,D,L,hD.le,hs,tests_fit ht htS hL,h₃,fun i => h₂ i n⟩
    ha hN hS hA hA' hJ hT he (hX₀ X (max_le_iff.mp h₄).1 ht hS' hN hNt hJ
      (hA'.trans (half_le_self (beta_pos _).le)) hh)

variable {X γ : ℝ} {J : Prizes}

theorem Estimate.anti (h : Estimate γ m C X t) (hn : 0 < n) (hS : S = n*t)
    (ha : 0 < a) (hN : a+S ≤ N) (hA : 0 ≤ A) (hA' : A ≤ beta t/2)
    (hj : X^8 ≤ (n:ℝ)^γ) (hNt : (N:ℝ)/t ≤ X^m) (hJ : (J.indices.card:ℝ) ≤ X^m) (τ : ℝ) :
    (clocks N).real {ω | J.free ω ∈ Set.Icc τ (τ+A)} ≤ C/X := by
  have hμ : MeasurePreserving (fun ξ : Timeline => ξ (0,N)) process (clocks N) := by
    simpa [duration] using clock_law 0 N
  change (clocks N).real (J.free ⁻¹' Set.Icc τ (τ+A)) ≤ _
  rw [← hμ.measureReal_preimage
    ((J.measurable_free measurableSet_Icc).nullMeasurableSet)]
  apply le_trans _ (h hn hS ha hN hA hA' hj hNt hJ τ)
  exact measureReal_mono fun _ hh => ⟨hh.1,Or.inl hh.2⟩

theorem Estimate.narrow (h : Estimate γ m C X t) (hn : 0 < n) (hS : S = n*t)
    (ha : 0 < a) (hN : a+S ≤ N) (hA : 0 ≤ A) (hA' : A ≤ beta t/2)
    (hj : X^8 ≤ (n:ℝ)^γ) (hNt : (N:ℝ)/t ≤ X^m) (hJ : (J.indices.card:ℝ) ≤ X^m)
    (hW : (↑(7*span X S:ℕ):ℝ) ≤ D) :
    process.real {ξ | ¬ Encounter.Narrow J a N A D ξ} ≤ C/X := by
  apply (Encounter.from_spread hW).trans
  apply le_trans _ (h hn hS ha hN hA hA' hj hNt hJ (Encounter.topReward J))
  refine measureReal_mono ?_
  intro ξ hh
  refine ⟨?_,Or.inr hh⟩
  exact Finset.sup'_le _ _ fun i hi =>
    (le_add_of_nonneg_left (show 0 ≤ flatLevel (J.site i) _ from Nat.cast_nonneg _)).trans
      (J.le_free hi _)

end
end KPZ.Offers
