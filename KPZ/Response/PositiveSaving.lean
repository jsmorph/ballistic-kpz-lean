module

public import KPZ.Calibration.Crossing
public import KPZ.Calibration.Identification
public import KPZ.Calibration.SpatialWidth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

def saving (t : ℝ≥0) (b : ℝ) :=
  {ω : Slice | b ≤ (seed 0 ω:ℝ) - speed*t}

theorem measurable_saving (t : ℝ≥0) (b : ℝ) : MeasurableSet (saving t b) :=
  measurableSet_le measurable_const (by fun_prop)

private theorem truncate (x B : ℝ) (hB : 0 < B) (a : ℝ) (ha : 0 ≤ a)
    (hx : 1 ≤ x → a = B) :
    exp x ≤ exp 1 + a + exp (2*x) / B := by
  rcases le_total x 1 with hl|hl
  · exact (exp_monotone hl).trans
      ((le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right (by positivity)))
  rw [hx hl]
  rcases le_total (exp x) B with hu|hu
  · exact hu.trans ((le_add_of_nonneg_left (exp_pos _).le).trans
      (le_add_of_nonneg_right (by positivity)))
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ hB,two_mul,exp_add]
  exact mul_le_mul_of_nonneg_left hu (exp_pos _).le

private theorem mass {t : ℝ≥0} {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (h₁ : exp 3 ≤ centeredMGF (1/b) t) (h₂ : centeredMGF (2/b) t ≤ B) :
    1 / B ≤ (clocks t).real (saving t b) := by
  let E := saving t b
  let X (ω : Slice) := (seed 0 ω:ℝ) - speed*t
  let Y (ω : Slice) := E.indicator (fun _ => B) ω
  let Z (ω : Slice) := exp (2/b * X ω)
  have hY : Integrable Y (clocks t) :=
    (integrable_const B).indicator (measurable_saving t b)
  have hZ : Integrable Z (clocks t) := seed_centered_integrable (by positivity) _
  have hu : centeredMGF (1/b) t ≤ ∫ ω, exp 1 + Y ω + Z ω/B ∂clocks t := by
    apply integral_mono (seed_centered_integrable (by positivity) _)
      (((integrable_const _).add hY).add (hZ.div_const B))
    intro ω
    change exp (1/b * X ω) ≤ exp 1 + Y ω + exp (2/b * X ω)/B
    rw [show 2/b * X ω = 2*(1/b * X ω) by ring]
    apply truncate _ _ hB _ (Set.indicator_nonneg (fun _ _ => hB.le) ω)
    intro hx
    apply Set.indicator_of_mem
    change b ≤ X ω
    rwa [div_mul_eq_mul_div,one_mul,le_div_iff₀ hb,one_mul] at hx
  rw [integral_add (f := fun ω => exp 1 + Y ω) ((integrable_const _).add hY) (hZ.div_const _),
    integral_add (integrable_const _) hY,integral_const,probReal_univ,one_smul,
    integral_div,show (∫ ω, Y ω ∂clocks t) = (clocks t).real E * B from
      integral_indicator_const _ (measurable_saving _ _)] at hu
  have he : 2 + exp 1 ≤ exp 3 := by
    rw [show (3:ℝ) = 1 + 2 by norm_num,exp_add]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos 1).le,add_one_le_exp 1]
  rw [div_le_iff₀ hB]
  change 1 ≤ (clocks t).real E * B
  have hz : (∫ ω, Z ω ∂clocks t) / B ≤ 1 := (div_le_one hB).mpr h₂
  linarith only [hz,hu,h₁,he]

/-- A fixed positive saving on the scale β has probability bounded away
from zero.  A long slab at unit pressure gives the lower moment and a
second tilt bounds the cost of truncating it. -/
theorem positive_saving (hg : BetaGrowth) (hf : FinitePressure) :
    ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop,
      p ≤ (clocks t).real (saving t (a * beta t)) := by
  obtain ⟨C,_,hc⟩ := hf 1 one_pos
  obtain ⟨M,hm⟩ := hg.bounded_pressure (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop (6:ℝ≥0)).and
    ((error_limit C).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have ht := lt_of_lt_of_le (by norm_num : (0:ℝ≥0) < 6) hT
  have ht' := NNReal.coe_pos.mpr ht
  have h₆ : (6:ℝ) ≤ T := by exact_mod_cast hT
  have h₂ : 2 ≤ T := (by norm_num : (2:ℝ≥0) ≤ 6).trans hT
  have he : C * log (2*T) < 1/2 * T := (div_lt_iff₀ ht').mp hT'
  have hd : Tendsto (fun t : ℝ≥0 => t/T) atTop atTop := tendsto_id.atTop_div_const ht
  refine ⟨1/T,1/exp (T*M),by positivity,by positivity,?_⟩
  filter_upwards [hd.eventually hc,hd.eventually hm,hd.eventually hg.normalized,
    eventually_gt_atTop 0] with t h₁ h₃ hn ht₀
  have ht₁ := NNReal.coe_pos.mpr ht₀
  have hl := h₁ T h₂
  rw [hn,mul_one,slabLogMGF,mul_div_cancel₀ _ ht.ne'] at hl
  have hu := (slabLogMGF_le (by norm_num : (0:ℝ) ≤ 2) ht (div_pos ht₀ ht)).trans
    (mul_le_mul_of_nonneg_left h₃ ht'.le)
  rw [slabLogMGF,mul_div_cancel₀ _ ht.ne'] at hu
  have hb := beta_pos (t/T)
  have hh := mass hb (exp_pos (T*M))
    ((le_log_iff_exp_le (centeredMGF_pos (one_div_pos.mpr hb).le t)).mp
      (by linarith only [h₆,hl,he]))
    ((log_le_iff_le_exp (centeredMGF_pos (div_nonneg (by norm_num) hb.le) t)).mp hu)
  refine hh.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  change 1/(T:ℝ) * beta t ≤ (seed 0 ω:ℝ) - speed*t
  refine le_trans ?_ (show beta (t/T) ≤ _ from hω)
  have hr := beta_ratio (div_pos ht₀ ht)
    (div_le_self ht₀.le (show 1 ≤ T from (by norm_num : (1:ℝ≥0) ≤ 6).trans hT))
  rw [NNReal.coe_div,div_right_comm,div_self ht₁.ne'] at hr
  exact (le_div_iff₀ (beta_pos _)).mp hr

end Response

end
end KPZ
