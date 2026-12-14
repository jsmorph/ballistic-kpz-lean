module

public import KPZ.Response.Asymptotic
public import KPZ.Response.Invariance

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

def scaledCurrent (V : ℝ≥0) (n : ℕ) :=
  (∫ p, gain walk n 0 p ∂sampleLaw V n) / beta n

variable {V D : ℝ≥0} {ρ : ProbabilityMeasure Profile}

theorem JointLimits.current (h : JointLimits V D) (hl : Localized (walkLaw V)) :
    Tendsto (scaledCurrent V) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := hl.gain_bound (p := 2) (by norm_num) (by norm_num)
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g,hg,P,_,_,hm,hj⟩ := h f hf
  have hd : TendstoInDistribution
      (fun i x => (beta (f (g i)))⁻¹ * gain walk (f (g i)) 0 x) atTop
      (continuumCurrent (Prod.fst + Prod.snd)) (fun i => sampleLaw V (f (g i)))
      (P : Measure (Line × Line)) := (hj 1 le_rfl).continuous_comp continuous_fst
  have hu := ((hf.comp hg).eventually hc).mono fun i hi =>
    (hi.scale (zero_lt_one.trans_le (beta_one_le _))).square_integral
  have he := weak_mean hd hu
  have h0 := hm.mean 0 (by norm_num)
  simp only [continuumCurrent,h0,zero_pow (by decide : 2 ≠ 0),zero_div] at he
  refine ⟨g,he.congr fun i => ?_⟩
  simp only [scaledCurrent,integral_const_mul,div_eq_inv_mul]

theorem stationary_mean (hρ : StationarySlopes ρ) (t : ℝ≥0) :
    (∫ p, output pinned t 0 p ∂(ρ : Measure Profile).prod (clocks t)) = 0 := by
  have he : output pinned t 0 =ᵐ[(ρ : Measure Profile).prod (clocks t)]
      fun p => rise 0 p.1 p.2 - speed*t := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with p hp
    simpa only [gain,pinned_zero,sub_zero] using stationary_gain hp t 0 p.1
  rw [integral_congr_ae he,integral_sub (hρ.growth_integrable _ _) (integrable_const _),
    integral_const,probReal_univ,one_smul,hρ.growth,sub_self]

private theorem PriceComparison.mean_gain {ε δ : ℝ} {R r : ℕ} {t : ℝ≥0}
    (h : PriceComparison (ρ : Measure Profile) pinned (walkLaw V) walk R ε)
    (hρ : StationarySlopes ρ) (hr : r ≤ R)
    (hg : ∀ i, Integrable (gain walk t i) (sampleLaw V t))
    (hb : InitialError (walkLaw V) walk t 0 r δ)
    (hs : InitialError (ρ : Measure Profile) pinned t 0 r δ) :
    |∫ p, gain walk t 0 p ∂sampleLaw V t| ≤ δ + (ε + δ) := by
  have h₁ := priceComparison_of_error (fun i => output_integrable h.right (hg i))
    (initialOutput_integrable h.right t r) hb
  have h₂ := priceComparison_of_error
    (fun i => output_integrable h.left (stationary_gain_integrable hρ t i))
    (initialOutput_integrable h.left t r) hs
  have ht := h₁.trans ((h.initialOutput t (r := 0) (by omega)).symm.trans h₂.symm)
  have hx := ht.close {0} (by simp) (Finset.singleton_nonempty _) (fun _ => 0)
  rw [walk_gain_zero]
  simpa only [pricedMax,Finset.sup'_singleton,add_zero,stationary_mean hρ,sub_zero,
    window_card,Nat.mul_zero,Nat.zero_add,Nat.cast_one,one_mul] using hx

theorem GaussianPrices.current (h : GaussianPrices ρ V) (hρ : StationarySlopes ρ)
    (hw : WidthUpper) (hB : Localized (walkLaw V)) (hH : Localized (stationaryLaw ρ)) :
    Tendsto (scaledCurrent V) atTop (𝓝 0) := by
  obtain ⟨d,e,C,hd,he,hC,hp⟩ := h
  obtain ⟨K,hK,hk⟩ := hw
  let ε := min (d/2) 1
  have hε : 0 < ε := lt_min (half_pos hd) one_pos
  have hεd : ε < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd)
  have hε' : ε ≤ 1 := min_le_right _ _
  have hb := hB.initial_error (translate_law V) (walk_integrable V) hε hε'
  have hs := hH.initial_error (stationaryLaw_translate hρ) (stationaryLaw_integrable hρ) hε hε'
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 4)).comp ht
  have hu := (((tendsto_rpow_neg_atTop he).comp ht).const_mul C).mul_const (√K)
  have hz := hl.add (hu.add hl)
  rw [mul_zero,zero_mul,zero_add,zero_add] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hp,hk,hb,hs,hB.gain_integrable,powerRadius_window hε hεd]
    with n hn hw hi hj hg hr
  have hR := powerRadius_lower ε n
  have hi' : InitialError (walkLaw V) walk n 0 (powerRadius ε n) ((n:ℝ)^(-4:ℝ)*beta n) :=
    fun i _ => (hi _ hR i).mean_abs (by norm_num)
  have hj' := initialError_pinned (r := 0) (fun i => (hj _ hR i).down (by norm_num))
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hle := sqrt_le_sqrt hw
  rw [sqrt_mul hK.le,sqrt_sq ha.le] at hle
  rw [Real.norm_eq_abs,scaledCurrent,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  apply (hn.mean_gain hρ (le_trans (Nat.le_add_right _ _) hr) hg hi' hj').trans
  simp only [Function.comp_apply,add_mul,mul_assoc]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle (by positivity)) hC.le) le_rfl)

end Response

end
end KPZ
