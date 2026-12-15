module

public import KPZ.TiltLaw.Exhaust
public import KPZ.TiltLaw.Entropy

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

def output (τ : Time) (d : Line) (w : Pair) := update τ (addDrift d w)

@[fun_prop] theorem measurable_output (τ : Time) (d : Line) : Measurable (output τ d) :=
  (measurable_update τ).comp (continuous_addDrift d).measurable

theorem comparison (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (τ : Time) (p : ℝ)
    {G : Line → ℝ} (hG : Continuous G) (hC : 0 ≤ C) (hb : ∀ f, |G f| ≤ C) :
    (∫ w, G (w.1+linearDrift p) ∂(σ.prod ν : Measure Pair)) =
    ∫ w, G (output τ (linearDrift p) w) ∂(σ.prod ν : Measure Pair) := by
  let μ := (σ.prod ν : Measure Pair)
  have ha : Tendsto (fun n => ∫ w, G (w.1+ramp n p) ∂μ) atTop
      (𝓝 (∫ w, G (w.1+linearDrift p) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hG.measurable.comp (measurable_fst.add measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hb _
    filter_upwards with w
    exact (hG.tendsto _).comp (tendsto_const_nhds.add (ramp_limit p))
  have hc : Tendsto (fun n => ∫ w, G (output τ (ramp n p) w) ∂μ) atTop
      (𝓝 (∫ w, G (output τ (linearDrift p) w) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hG.measurable.comp (measurable_output _ _)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hb _
    filter_upwards [evolve_limit hρ hl τ p] with w hw
    exact (hG.tendsto _).comp (((continuous_recenter_left 0).tendsto _).comp hw)
  obtain ⟨K,hK⟩ := log_ratio hρ hl h hV τ p
  have ht : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hi := invariant hρ hl τ
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  have hz : Tendsto (fun ε : ℝ => 2*C*ε) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hu.const_mul (2*C)
  apply ge_of_tendsto hz
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  rw [show 2*ε*(2*C*ε) = C*(4*ε^2+0) by ring]
  apply le_of_tendsto_of_tendsto ((ha.sub hc).abs.const_mul (2*ε))
    ((tendsto_const_nhds.add ht).const_mul C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨F,hF,hR,hE⟩ := hK hn
  have hb' := test_bound (hG.measurable.comp (measurable_output τ (ramp n p)))
    (fun w => hb _) hR (hF.mass hi) hε
  simp only [Function.comp_apply,output] at hb'
  rw [hF.change hi hG.measurable] at hb'
  exact hb'.trans (mul_le_mul_of_nonneg_left (by linarith only [abs_le.mp hE]) hC)

def advance (τ : Time) (p : ℝ) (w : Pair) := output τ (linearDrift p) w - linearDrift p

@[fun_prop] theorem measurable_advance (τ : Time) (p : ℝ) : Measurable (advance τ p) :=
  (measurable_output _ _).sub measurable_const

theorem stationary (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (τ : Time) (p : ℝ) :
    MeasurePreserving (advance τ p) (σ.prod ν : Measure Pair) σ := by
  refine ⟨measurable_advance _ _,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro G
  have hf : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  have he := integral_map (μ := (σ.prod ν : Measure Pair)) hf.measurable.aemeasurable
    G.continuous.aestronglyMeasurable
  rw [hf.map_eq] at he
  rw [integral_map (measurable_advance _ _).aemeasurable G.continuous.aestronglyMeasurable,he]
  have hc := comparison hρ hl h hV τ p
    (G := fun f => G (f-linearDrift p))
    (G.continuous.comp (continuous_id.sub continuous_const)) (norm_nonneg G)
    (fun f => by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
  simp only [add_sub_cancel_right] at hc
  exact hc.symm

end
end KPZ.TiltLaw
