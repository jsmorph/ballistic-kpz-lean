module

public import KPZ.Response.PositiveSaving
public import KPZ.Response.BetaUpperGrowth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

private theorem quadratic_gain {a q : ℝ} {t : ℝ≥0} (ha : 0 < a) (hq : 0 < q) :
    2 * centeredMGF (q / beta t) t + (clocks t).real (saving t (a*beta t)) * (q*a)^2 ≤
      1 + centeredMGF (2*q / beta t) t := by
  let E := saving t (a * beta t)
  let F (z : ℝ) (ω : Slice) := exp (z / beta t * ((seed 0 ω:ℝ) - speed*t))
  let Y := E.indicator (fun _ => (q*a)^2)
  have hb := beta_pos t
  have hF (z : ℝ) (hz : 0 ≤ z) : Integrable (F z) (clocks t) :=
    seed_centered_integrable (by positivity) _
  have hY : Integrable Y (clocks t) :=
    (integrable_const _).indicator (measurable_saving t _)
  have h : (∫ ω, 2 * F q ω + Y ω ∂clocks t) ≤
      ∫ ω, 1 + F (2*q) ω ∂clocks t := by
    apply integral_mono (((hF _ hq.le).const_mul _).add hY)
      ((integrable_const _).add (hF _ (by positivity)))
    intro ω
    change 2 * F q ω + Y ω ≤ 1 + F (2*q) ω
    have he : F (2*q) ω = (F q ω)^2 := by
      unfold F
      rw [show 2*q/beta t*((seed 0 ω:ℝ)-speed*t) =
        q/beta t*((seed 0 ω:ℝ)-speed*t) + q/beta t*((seed 0 ω:ℝ)-speed*t)
        by ring,exp_add,pow_two]
    have hy : Y ω ≤ (F q ω-1)^2 := by
      by_cases hw : ω ∈ E
      · rw [show Y ω = (q*a)^2 from Set.indicator_of_mem hw _]
        have hx : a * beta t ≤ (seed 0 ω:ℝ)-speed*t := hw
        have hu := mul_le_mul_of_nonneg_left hx (div_pos hq hb).le
        rw [show q/beta t * (a*beta t) = q*a by field_simp] at hu
        apply pow_le_pow_left₀ (by positivity)
        unfold F
        linarith only [hu,add_one_le_exp (q/beta t * ((seed 0 ω:ℝ)-speed*t))]
      · rw [show Y ω = 0 from Set.indicator_of_notMem hw _]
        exact sq_nonneg _
    linarith only [hy,he]
  rw [integral_add ((hF _ hq.le).const_mul _) hY,integral_const_mul,
    integral_add (integrable_const _) (hF _ (by positivity)),integral_const,probReal_univ,one_smul,
    show (∫ ω, Y ω ∂clocks t) = (clocks t).real E * (q*a)^2 from
      integral_indicator_const _ (measurable_saving _ _)] at h
  exact h

/-- The strict MGF deficit follows directly from the pressure estimate,
using a second tilt and positive savings at one fixed threshold. -/
theorem singleton_deficit (hg : BetaGrowth) (hu : BetaUpperGrowth) (hf : FinitePressure) :
    ∃ q d : ℝ, 0 < q ∧ 0 < d ∧ ∀ᶠ t : ℝ≥0 in atTop,
      centeredMGF (q / beta t) t ≤ 1-d := by
  obtain ⟨a,p,ha,hp,h⟩ := positive_saving hg hf
  obtain ⟨q,hq,hs⟩ := hu.small_tilt (show 0 < p*a^2/2 by positivity)
  refine ⟨q,p*(q*a)^2/4,hq,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with t ht h
  linarith only [hs t ht,quadratic_gain (t := t) ha hq,
    mul_le_mul_of_nonneg_right h (sq_nonneg (q*a))]

theorem interpolate_deficit {t : ℝ≥0} {q z d : ℝ}
    (hq : 0 < q) (hd : 0 ≤ d) (hz : q/2 ≤ z) (hz' : z ≤ q)
    (h : centeredMGF q t ≤ 1-d) : centeredMGF z t ≤ 1-d/2 := by
  let a := z/q
  have ha : 1/2 ≤ a := (le_div_iff₀ hq).mpr (by linarith only [hz])
  have ha₀ : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 1/2).trans ha
  have ha₁ : a ≤ 1 := (div_le_one hq).mpr hz'
  have hz₀ := (half_pos hq).le.trans hz
  let F (ω : Slice) := exp (q * ((seed 0 ω:ℝ) - speed*t))
  have hi : Integrable F (clocks t) := seed_centered_integrable hq.le t
  have hu : centeredMGF z t ≤ ∫ ω, a*F ω + (1-a) ∂clocks t := by
    apply integral_mono (seed_centered_integrable hz₀ _) ((hi.const_mul _).add (integrable_const _))
    intro ω
    let X := (seed 0 ω:ℝ) - speed*t
    have he := convexOn_exp.2 (Set.mem_univ (q*X)) (Set.mem_univ 0) ha₀
      (sub_nonneg.mpr ha₁) (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
      show a*(q*X) = z*X by unfold a; field_simp] at he
    exact he
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hu
  change centeredMGF z t ≤ a * centeredMGF q t + (1-a) at hu
  linarith only [hu,mul_le_mul_of_nonneg_left h ha₀,mul_le_mul_of_nonneg_right ha hd]

theorem short_extension {s t : ℝ≥0} {q d : ℝ} (ht : 0 < t) (hs : s ≤ t)
    (hq : 0 < q) (hd : 0 ≤ d) (h : centeredMGF (q / beta (s+t)) (s+t) ≤ 1-d) :
    centeredMGF (q/2 / beta t) (s+t) ≤ 1-d/2 := by
  have hb := beta_pos t
  have hb' := beta_pos (s+t)
  have ht₀ := NNReal.coe_pos.mpr ht
  have htt : t ≤ s+t := by simp
  refine interpolate_deficit (div_pos hq hb') hd ?_ ?_ h
  · rw [div_right_comm]
    exact div_le_div_of_nonneg_left (half_pos hq).le hb (beta_mono ht htt)
  have hh := (div_le_div_iff₀ (NNReal.coe_pos.mpr (ht.trans_le htt)) hb').mp (beta_ratio ht htt)
  rw [NNReal.coe_add] at hh
  have hb₂ : beta (s+t) ≤ 2 * beta t := by
    apply le_of_mul_le_mul_left _ ht₀
    linarith only [hh,mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hs) hb.le]
  rw [div_le_div_iff₀ hb hb']
  linarith only [mul_le_mul_of_nonneg_left hb₂ hq.le]

end Response

end
end KPZ
