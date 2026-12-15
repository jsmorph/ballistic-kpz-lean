module

public import KPZ.Offers.Scales

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {J : Prizes} {s : ℝ≥0} {δ γ U α σ η ε b X c : ℝ}

theorem slack (hU : 1 ≤ U) (hs : 1 ≤ s) (ht : s ≤ t)
    (he : (t:ℝ) = U^α*s) (h : 2*U^ε ≤ c*U^(α*η))
    (hg : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → c*((t:ℝ)/s)^η ≤ beta t/beta s) :
    U^ε*beta s ≤ beta t/2 := by
  have h₁ := hg s t hs ht
  rw [he,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)).ne',
    ← rpow_mul (zero_le_one.trans hU)] at h₁
  have h₂ := (le_div_iff₀ (beta_pos s)).mp (h.trans h₁)
  linarith only [h₂]

def SmallInterval (J : Prizes) (N : ℝ≥0) (A p : ℝ) :=
  ∀ τ : ℝ, (clocks N).real {ω | J.free ω ∈ Set.Icc τ (τ+A)} ≤ p

def AtCuts (J : Prizes) (N : ℝ≥0) (A l W p : ℝ) :=
  ∀ a : ℝ≥0, 0 < a → (a:ℝ)+l ≤ N →
    process.real {ξ | ¬Encounter.Narrow J a N A W ξ} ≤ p

theorem one_cut (hδ : 0 < δ) (hδ' : δ < 1) (b : ℝ) :
    ∃ ε σ : ℝ, 0 < ε ∧ 0 < σ ∧
      ∀ᶠ U : ℝ in atTop, ∀ {s N : ℝ≥0} {J : Prizes} {A : ℝ}, 1 ≤ s → (N:ℝ) = U*s →
      (J.indices.card:ℝ) ≤ U^b → 0 ≤ A → A ≤ U^ε*beta s →
      SmallInterval J N A (U^(-σ)) ∧ AtCuts J N A (U^δ*s) (U^δ*spatialWidth s) (U^(-σ)) := by
  obtain ⟨γ,hγ,hγ',h⟩ := cut
  obtain ⟨c,η,hc,hη,hg⟩ := beta_growth
  let α := δ/4
  let σ := α*γ/8
  let ε := α*η/2
  have hα : 0 < α := by unfold α; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hsδ : σ+2*α < δ := by
    unfold σ
    have h₁ : 4*α = δ := by unfold α; ring
    linarith only [h₁,hα,mul_le_mul_of_nonneg_left hγ' hα.le]
  obtain ⟨m,hm,hb⟩ := dominates hσ b
  obtain ⟨C,X₀,hC,hh⟩ := h m hm
  obtain ⟨T,hT⟩ := eventually_atTop.mp hh
  refine ⟨ε,σ/2,he,half_pos hσ,?_⟩
  filter_upwards [eventually_ge_atTop 1,absorbs hsδ 140,absorbs hδ' 2,
    grow (show ε < α*η by unfold ε; linarith only [mul_pos hα hη]) hc 2,
    (tendsto_rpow_atTop hσ).eventually_ge_atTop X₀,
    (tendsto_rpow_atTop hα).eventually_ge_atTop T,
    (tendsto_rpow_atTop (half_pos hσ)).eventually_ge_atTop C]
    with U hU hr hδu hcu hX htu hhu s N J A hs hN hJ hA hv
  have hU₀ := zero_lt_one.trans_le hU
  obtain ⟨n,hn,hj,t,S,hS,ht,heq,hSN,hw⟩ :=
    powers hU hα hσ hγ (by unfold σ; linarith) hs hr
  have ht' : T ≤ t := NNReal.coe_le_coe.mp (htu.trans (heq.symm ▸
    (le_mul_of_one_le_right (by positivity) (show 1 ≤ (s:ℝ) from hs))))
  have hv' := hv.trans (slack hU hs ht heq hcu hg)
  have hNt : (N:ℝ)/t ≤ (U^σ)^m := by
    apply le_trans _ (hb U hU).1
    rw [div_le_iff₀ (NNReal.coe_pos.mpr (zero_lt_one.trans_le (hs.trans ht))),hN]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hU₀.le
  have hJ' := hJ.trans (hb U hU).2
  have hu : C/U^σ ≤ U^(-(σ/2)) := by
    rw [rpow_neg hU₀.le,div_le_iff₀ (by positivity),inv_mul_eq_div,← rpow_sub hU₀,
      show σ-σ/2 = σ/2 by ring]
    exact hhu
  have hh' : Estimate γ m C (U^σ) t := hT _ ht' _ hX
  constructor
  · have h₁ : 0 < S := by rw [hS]; exact mul_pos (by positivity) (zero_lt_one.trans_le (hs.trans ht))
    have h₂ : S+S ≤ N := by
      rw [← NNReal.coe_le_coe,NNReal.coe_add,hN]
      rw [rpow_one] at hδu
      linarith only [hSN,mul_le_mul_of_nonneg_right hδu s.coe_nonneg]
    exact fun τ => (hh'.anti hn hS h₁ h₂ hA hv' hj hNt hJ' τ).trans hu
  intro a ha ha'
  have h₂ : a+S ≤ N := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add]
    exact (add_le_add_right hSN _).trans ha'
  exact (hh'.narrow hn hS ha h₂ hA hv' hj hNt hJ' hw).trans hu

end
end KPZ.Offers
