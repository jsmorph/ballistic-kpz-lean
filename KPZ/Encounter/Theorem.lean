module

public import KPZ.Encounter.Weighted
public import KPZ.Response.LateTheorem

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus
open Marks (Slices Marked cutsLaw marked_at)
open Experiment Real

open Fields

variable {n : ℝ≥0}

private theorem merge {d θ C : ℝ} (hn : 1 ≤ (n:ℝ)) (hθ : θ ≤ 1) (hC : 0 < C) :
    ENNReal.ofReal (((n:ℝ)^1)⁻¹) + ENNReal.ofReal (C*(n:ℝ)^(-d)) +
      ENNReal.ofReal (((2:ℝ)^(1/2:ℝ)+1+1)*(n:ℝ)^(-(θ/4))) ≤
    ENNReal.ofReal ((1+C+((2:ℝ)^(1/2:ℝ)+1+1))*(n:ℝ)^(-2*min (θ/8) (d/2))) := by
  have h : 2*min (θ/8) (d/2) ≤ θ/4 := by linarith only [min_le_left (θ/8) (d/2)]
  have h' : 2*min (θ/8) (d/2) ≤ d := by linarith only [min_le_right (θ/8) (d/2)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),pow_one,← rpow_neg_one]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul (1+C),add_mul 1 C,one_mul]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hC.le))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  all_goals exact rpow_le_rpow_of_exponent_le hn (by linarith)

/-- The one-system estimate in the first part of §29. -/
theorem bulk :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ ζ : ℝ, 0 < ζ → ζ < ρ → ζ < 1/2 →
      ∀ᶠ b : ℝ in atTop, ∃ a₀ d H : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 < d ∧ d ≤ 1 ∧ 0 < H ∧
      ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℝ≥0 in atTop, ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ e : Experiment,
        e.Admissible ⌊(n:ℝ)^a*spatialWidth n⌋₊ ((n:ℝ)^(-a)*spatialWidth n) →
        ∃ good : Set Sample, MeasurableSet good ∧
          (mass e (n^(1+ζ))).real goodᶜ ≤ H*(n:ℝ)^(-2*d) ∧
          ∀ q ∈ good, Bulk e n (n^(1+ζ)) ρ τ ((log (n:ℝ))^b) q := by
  obtain ⟨b₁,K,hb₁,hK,hk⟩ := Truncation.slope_control angular_contraction Centered.tail
    beta_growth superlinear_loss
  obtain ⟨b₂,_,hi⟩ := Truncation.integrated angular_contraction Centered.tail
    beta_growth superlinear_loss
  filter_upwards [all_cuts,show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with ρ hc hρ hρ' ζ hζ hζ' hζ''
  change ρ < 1 at hρ'
  obtain ⟨ε,θ,hε,hε',hθ,hθ',hc⟩ := hc
  obtain ⟨u,hu,hearly⟩ := early_mass angular_contraction Centered.tail beta_growth
    superlinear_loss (show 0 < ρ/8 by positivity) (by linarith)
  obtain ⟨v,d,C,hv,_,hd,hC,hlate⟩ := Late.encounter_late hζ hζ''
  let a₀ := min ε (min u v)
  have ha₀ : a₀ ≤ 1 := (min_le_left _ _).trans hε'
  have hθ₁ : 0 < θ/4 := by positivity
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [eventually_ge_atTop b₁,eventually_ge_atTop b₂] with b hb hb'
  refine ⟨a₀,min (θ/8) (d/2),1+C+((2:ℝ)^(1/2:ℝ)+1+1),lt_min hε (lt_min hu hv),
    ha₀,lt_min (by positivity) (by positivity),(min_le_left _ _).trans (by linarith),
    by positivity,?_⟩
  intro τ hτ
  let K' := 4*(3+K)
  have hK' : 0 < K' := by unfold K'; linarith
  have hρ₀ : 0 < 1-ρ/2 := by linarith
  filter_upwards [ht.eventually_ge_atTop 8,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    Late.horizon hζ hζ'',hk,hi 1,hearly 1,hlate,Truncation.decay (6*K') 1,
    Annulus.log_absorb one_pos one_pos b,encounter_mass hθ₁,
    eventually_large hρ₀ ((spatialWidth_tendsto beta_growth).eventually_ge_atTop (6/τ)),
    hc ζ hζ hζ' b (τ/2) (hb₁.trans_le hb) (half_pos hτ)]
    with n hn hl hN hk hi hearly hlate hd' hL' hm hw hc a _ ha e he
  change 8 ≤ (n:ℝ) at hn
  change 1 ≤ log (n:ℝ) at hl
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hn₀ := zero_lt_one.trans_le hn'
  have hW := spatialWidth_pos (NNReal.coe_pos.mp hn₀)
  let N := n^(1+ζ)
  let L := (log (n:ℝ))^b
  let g := (n:ℝ)^(-a)*spatialWidth n
  let R := τ*spatialWidth (n^(1-ρ/2))
  have hg : 0 < g := by unfold g; positivity
  have hR : 6 ≤ R := (div_le_iff₀' hτ).mp (hw (n^(1-ρ/2)) (by rw [NNReal.coe_rpow]))
  have he' := he.widen hn' (ha.trans ha₀)
  have hA : a ≤ ε := ha.trans (min_le_left _ _)
  have hU : a ≤ u := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hV : a ≤ v := ha.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₁ := hearly N hN.1 hN.2.2 e ⟨he'.1,fun i hi => ⟨(he'.2 i hi).1,
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn' (neg_le_neg hU))
      hW.le).trans (he'.2 i hi).2⟩⟩
  have h₂ := hlate a hV e g hg he
  obtain ⟨D,hD,hL,hk⟩ := hk
  have hL₁ : 4+3*D ≤ L := hL _ hb
  rw [one_mul,rpow_one] at hL'
  have h₃ := clipped_small hn' hN.2.2 hK' hL' (show 1 ≤ L by linarith) hd'
  have h₄ := hi L (rpow_le_rpow_of_exponent_le hl hb') N hN.2.2 e _ he'
  have hc' (J : Prizes) (hJ : J = e.A ∨ J = e.B) :
      Common J N ((n:ℝ)^(1-ρ/8)) (8*L) (R/2) ((n:ℝ)^(-θ)) := by
    rw [show R/2 = τ/2*spatialWidth (n^(1-ρ/2)) by unfold R; ring]
    exact hc a hA J (prize_sites he hJ)
  have h₅ := total_bound hn he' hg hD hL₁ hR (by positivity)
    (hc' _ (.inl rfl)) (hc' _ (.inr rfl)) (fun _ ht => exception_at_cut hn ht hN.2.2 hK hk)
    (hm N hN.1 hN.2.2 e g hg he')
  have h₆ := h₅.trans ((add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h₃)) h₄).trans
    (Late.combine hn' hθ' (show (0:ℝ) < 2 by norm_num)))
  obtain ⟨U,hu,hh,hU⟩ := good_mass (τ := τ) hn hN.1 he' hD hL₁ hρ rfl
  have h₇ := hh.trans ((add_le_add (add_le_add h₁ h₂) h₆).trans (merge hn' hθ' hC))
  refine ⟨U,hu,?_,hU⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₇).trans_eq (ENNReal.toReal_ofReal
    (by positivity))

end
end KPZ.Encounter
