module

public import KPZ.Response.MeanGain
public import KPZ.Response.MeanDeficit

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium ProbabilityTheory Calibration

variable {U V : ℝ≥0} {a : ℝ}

theorem scale_walk_law (he : a^2*(V:ℝ) = U) :
    MeasurePreserving (fun x : Heights => a • x) (walkLaw V) (walkLaw U) := by
  refine ⟨by fun_prop,?_⟩
  have he' : NNReal.mk (a^2) (sq_nonneg _) * V = U := by ext; exact he
  have h := Measure.infinitePi_map_pi (fun _ : ℤ => gaussianReal 0 V)
    (f := fun _ x => a*x) (fun _ => by fun_prop)
  simp only [gaussianReal_map_const_mul,mul_zero,he'] at h
  exact h

private theorem gain_convex (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℝ≥0)
    (x : Heights) {ω : Slice} (hω : Regular ω) :
    gain walk t 0 (a • x,ω) ≤
      a * gain walk t 0 (x,ω) + (1-a)*((height 0 ω : ℝ) - speed*t) := by
  have he (i) : walk i (a • x) = a * walk i x := by
    simp [walk,Finset.mul_sum,mul_sub]
  obtain ⟨B,w,p,e⟩ := evolution_attained (fun i => walk i (a • x)) hω 0
  have h₀ : (score w : ℝ) ≤ height 0 ω := by
    rw [height_reversal,Function.comp_apply,Nat.cast_le]
    exact p.le_best.trans ((hω.2 0).le_seed B)
  have h₁ := path_le_evolution (fun i => walk i x) hω p
  simp only [gain,output,walk_zero,sub_zero,e]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_left h₁ ha]

private theorem current_convex (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : a^2*(V:ℝ) = U) (hU : Localized (walkLaw U)) (hV : Localized (walkLaw V)) :
    ∀ᶠ n : ℕ in atTop, scaledCurrent U n ≤
      a * scaledCurrent V n + (1-a)*((mean n - speed*n) / beta n) := by
  filter_upwards [hU.gain_integrable,hV.gain_integrable] with n hu hv
  have hm := (scale_walk_law he).prod (MeasurePreserving.id (clocks n))
  have hi : Integrable (fun p : Heights × Slice => (height 0 p.2 : ℝ) - speed*n)
      (sampleLaw V n) := ((height_integrable n).comp_snd _).sub (integrable_const _)
  have h : (∫ p, gain walk n 0 p ∂sampleLaw U n) ≤
      ∫ p, a*gain walk n 0 p + (1-a)*((height 0 p.2 : ℝ) - speed*n) ∂sampleLaw V n := by
    rw [← integral_preserving hm (gain_measurable measurable_walk n 0)]
    apply integral_mono_ae (hm.integrable_comp_of_integrable (hu 0))
      (((hv 0).const_mul _).add (hi.const_mul _))
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae n)] with p hp
    have h' := gain_convex ha ha' n p.1 hp
    rw [NNReal.coe_natCast] at h'
    exact h'
  rw [integral_add ((hv 0).const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,integral_sub ((height_integrable n).comp_snd _) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_fun_snd (fun ω => (height 0 ω : ℝ)),
    probReal_univ,one_smul,mean_height] at h
  rw [scaledCurrent,scaledCurrent,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h (beta_pos _).le

variable {L : ℝ}

private theorem current_not_lt (hL : L < 0)
    (hf : Tendsto (fun n : ℕ => (mean n - speed*n) / beta n) atTop (𝓝 L))
    (hU : Localized (walkLaw U)) (hV : Localized (walkLaw V))
    (hu : Tendsto (scaledCurrent U) atTop (𝓝 0))
    (hv : Tendsto (scaledCurrent V) atTop (𝓝 0)) : ¬ U < V := by
  intro h
  have h' := NNReal.coe_lt_coe.mpr h
  have hp := U.coe_nonneg.trans_lt h'
  let a := √((U:ℝ) / V)
  have ha : 0 ≤ a := sqrt_nonneg _
  have ha' : a < 1 := by
    unfold a
    rw [sqrt_lt' one_pos,one_pow]
    exact (div_lt_one hp).mpr h'
  have he : a^2*(V:ℝ) = U := by
    unfold a
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']
  have hn := le_of_tendsto_of_tendsto hu ((hv.const_mul a).add (hf.const_mul (1-a)))
    (current_convex ha ha'.le he hU hV)
  rw [mul_zero,zero_add] at hn
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr ha') hL).not_ge hn

/-- Convexity in the standard deviation and the strict flat deficit give
uniqueness of the Gaussian variance for which the scaled current tends to zero. -/
theorem current_unique (hL : L < 0)
    (hf : Tendsto (fun n : ℕ => (mean n - speed*n) / beta n) atTop (𝓝 L))
    (hU : Localized (walkLaw U)) (hV : Localized (walkLaw V))
    (hu : Tendsto (scaledCurrent U) atTop (𝓝 0))
    (hv : Tendsto (scaledCurrent V) atTop (𝓝 0)) : U = V :=
  le_antisymm (not_lt.mp (current_not_lt hL hf hV hU hv hu))
    (not_lt.mp (current_not_lt hL hf hU hV hu hv))

end Response

end
end KPZ
