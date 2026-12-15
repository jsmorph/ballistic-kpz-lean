module

public import KPZ.ClockPath.Solution
public import KPZ.ClockPath.StrongLaw

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

open Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℤ → ℝ≥0 → Ω → ℕ} {F : ℤ → ℝ → Ω → ℕ}

def normalized (F : ℤ → ℝ → Ω → ℕ) (i : ℝ≥0 → ℤ) (t : ℝ≥0) (ω : Ω) :=
  ((F (i t) t ω : ℝ) - speed*t) / cubeScale t

namespace PoissonFamily

variable (h : PoissonFamily N P)
include h

theorem speed_limit (hf : Evolves N F P) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, Tendsto (fun t : ℝ => (F i t ω : ℝ)/t) atTop (𝓝 speed) := by
  have hs := h.histories_ae (p := fun w => ∀ i : ℤ,
    Tendsto (fun t : ℝ => (height i (w t) : ℝ)/t) atTop (𝓝 speed)) strong_law
  filter_upwards [hs,h.eq_solution hf] with ω hs he i
  exact (hs i).congr fun t => congrArg (fun k : ℕ => (k:ℝ)/t) (congrFun (congrFun he.symm i) t)

theorem at_site (hf : Evolves N F P) (j : ℤ) (t : ℝ≥0) :
    IdentDistrib (fun ω => (F j t ω : ℝ)) (fun w => (height 0 w : ℝ)) P (clocks t) := by
  have he : IdentDistrib (H j t) (height 0) process (clocks t) :=
    ⟨((measurable_height j).comp (measurable_history _)).aemeasurable,
      (measurable_height _).aemeasurable,height_law _ _⟩
  have hi := (h.path_law hf).comp (u := fun x => x j t)
    ((measurable_pi_apply _).comp (measurable_pi_apply _))
  exact (hi.trans he).comp (u := fun k : ℕ => (k:ℝ)) .of_discrete

theorem normalized_law (hf : Evolves N F P) (i : ℝ≥0 → ℤ) (t : ℝ≥0) :
    IdentDistrib (normalized F i t) (fluctuation cubeScale t) P (clocks t) :=
  (h.at_site hf (i t) t).comp (u := fun x => (x-speed*t)/cubeScale t) (by fun_prop)

theorem mean_eq (hf : Evolves N F P) (i : ℝ≥0 → ℤ) :
    (fun t : ℝ≥0 => ∫ ω, (F (i t) t ω : ℝ) ∂P) = mean := by
  funext t
  exact (h.at_site hf (i t) t).integral_eq.trans (mean_height t 0)

theorem variance_eq (hf : Evolves N F P) (i : ℝ≥0 → ℤ) :
    (fun t : ℝ≥0 => variance (fun ω => (F (i t) t ω : ℝ)) P) = heightVariance := by
  funext t
  exact (h.at_site hf (i t) t).variance_eq

end PoissonFamily

theorem flat_poisson.{u} :
    0 < speed ∧ ∃ a : ℝ, 0 < a ∧ FlatLimit cubeScale a GOE.tracyWidom ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : ℤ → ℝ≥0 → Ω → ℕ} {F : ℤ → ℝ → Ω → ℕ},
        PoissonFamily N P → Evolves N F P →
        (∀ᵐ ω ∂P, ∀ j : ℤ, Tendsto (fun t : ℝ => (F j t ω : ℝ)/t) atTop (𝓝 speed)) ∧
        ∀ i : ℝ≥0 → ℤ,
          TendstoInDistribution (normalized F i) atTop (fun x => a*x)
            (fun _ => P) (GOE.tracyWidom : Measure ℝ) ∧
          (∀ k : ℕ, Tendsto (fun t => ∫ ω, normalized F i t ω ^ k ∂P)
            atTop (𝓝 (a^k * moment GOE.tracyWidom k))) ∧
          (∀ p : ℝ, 0 ≤ p → Tendsto (fun t => ∫ ω, |normalized F i t ω|^p ∂P)
            atTop (𝓝 (a^p * ∫ x, |x|^p ∂(GOE.tracyWidom : Measure ℝ)))) ∧
          (fun t : ℝ≥0 => (∫ ω, (F (i t) t ω : ℝ) ∂P) -
            (speed*t + a*moment GOE.tracyWidom 1*cubeScale t)) =o[atTop] cubeScale ∧
          (fun t : ℝ≥0 => variance (fun ω => (F (i t) t ω : ℝ)) P) ~[atTop]
            (fun t => a^2*lawVariance GOE.tracyWidom*(t:ℝ)^(2/3:ℝ)) := by
  obtain ⟨hv,a,ν,ha,hν,hvar,hl⟩ := theorem_1_1
  obtain rfl := goe_unique GOE.tracyWidom_edge hν
  refine ⟨hv,a,ha,hl,?_⟩
  intro Ω _ P _ N F h hf
  refine ⟨h.speed_limit hf,fun i => ?_⟩
  have hi := h.normalized_law hf i
  refine ⟨⟨fun t => (hi t).aemeasurable_fst,hl.distribution.aemeasurable_limit,?_⟩,
    fun k => ?_,fun p hp => ?_,?_,?_⟩
  · exact hl.distribution.tendsto.congr fun t => Subtype.ext (hi t).map_eq.symm
  · exact (hl.moments k).congr fun t => ((hi t).pow (n := k)).integral_eq.symm
  · exact (hl.absolute_moments ha hp).congr fun t =>
      ((hi t).comp (u := fun x => |x|^p) (by fun_prop)).integral_eq.symm
  · have he := h.mean_eq hf i
    simpa only [← he] using hl.mean_littleO
  · rw [h.variance_eq hf i]
    exact hl.variance_equivalent ha hvar

end
end KPZ.ClockPath
