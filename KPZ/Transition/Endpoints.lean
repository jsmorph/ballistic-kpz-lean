module

public import KPZ.Transition.Swap
public import KPZ.Flat.Endpoints

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
open Flat (Growth Adjoint along against back short)
noncomputable section

variable {n m : ℕ} {α x : Fin n → ℝ} {β z : Fin m → ℝ} {σ : LineLaw} {P Q : FieldLaw}

private theorem probe_limit {f : ℕ → Flat.Images} {g : Flat.Images}
    (ho : Tendsto (fun k (j : Fin n) => (f k).2 (x j)) atTop (𝓝 (fun j => g.2 (x j))))
    (hi : Tendsto (fun k (i : Fin m) => (f k).1 (z i+0)) atTop (𝓝 (fun i => g.1 (z i+0)))) :
    Tendsto (fun k => probe α x β z 0 (f k)) atTop (𝓝 (probe α x β z 0 g)) :=
  ((Jump.continuous_vectorCharacter α β).tendsto _).comp (ho.prodMk_nhds hi)

private theorem correlation_limit {s t : ℕ → Time} {G : Flat.Double → Flat.Images}
    (h : ∀ᵐ w ∂((σ.prod Q).prod P : Measure Flat.Double),
      Tendsto (fun k => probe α x β z 0 (Flat.bridge (s k) (t k) w)) atTop
        (𝓝 (probe α x β z 0 (G w)))) :
    Tendsto (fun k => correlation σ P Q α x β z (s k) (t k) 0) atTop
      (𝓝 (∫ w, probe α x β z 0 (G w) ∂((σ.prod Q).prod P : Measure Flat.Double))) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun _ => ((continuous_probe _ _ _ _ _).measurable.comp
      (Flat.measurable_bridge _ _)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => (Jump.norm_vectorCharacter _ _ _ _).le) h

private theorem left_limit (P : FieldLaw) (hQ : Normalized σ Q) (t : Time)
    (α x : Fin n → ℝ) (β z : Fin m → ℝ) :
    Tendsto (fun k => correlation σ P Q α x β z (short k) t 0) atTop
      (𝓝 (statistic σ P t α x β z)) := by
  have hi := (Flat.via (Flat.future σ P Q)
    ((continuous_probe α x β z 0).measurable.comp (Flat.measurable_along t))).integral_eq
  simp only [Function.comp_def] at hi
  rw [statistic,← hi]
  apply correlation_limit (s := short) (t := fun _ => t)
    (G := fun w => along t (w.1.1,w.2))
  have hm := (Flat.sign_law hQ.brownian Q).comp (Flat.past σ P Q)
  filter_upwards [ae_all_iff.mpr (fun i =>
    hm.quasiMeasurePreserving.ae (Flat.initial hQ (z i+0)))] with w hw
  have hb : Tendsto (fun k (i : Fin m) => back (short k) w.1 (z i+0)) atTop
      (𝓝 (fun i => w.1.1 (z i+0))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [back,Function.comp_apply,Flat.sign,ContinuousMap.neg_apply,neg_neg] using (hw i).neg
  exact probe_limit (f := fun k => Flat.bridge (short k) t w)
    (g := along t (w.1.1,w.2)) tendsto_const_nhds hb

private theorem right_limit (hP : Normalized σ P) (ha : Adjoint σ Q) (t : Time)
    (h : (∑ j, α j) + ∑ i, β i = 0) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    Tendsto (fun k => correlation σ P Q α x β z t (short k) 0) atTop
      (𝓝 (statistic σ Q t α x β z)) := by
  have he : statistic σ Q t α x β z =
      ∫ w, probe α x β z 0 (against t w) ∂(σ.prod Q : Measure Pair) := by
    simpa only [statistic,Function.comp_def,probe_pin h] using
      ((ha t).comp (continuous_probe α x β z 0).measurable).integral_eq
  have hi := (Flat.via (Flat.past σ P Q)
    ((continuous_probe α x β z 0).measurable.comp (Flat.measurable_against t))).integral_eq
  simp only [Function.comp_def] at hi
  rw [he,← hi]
  apply correlation_limit (s := fun _ => t) (t := short) (G := fun w => against t w.1)
  filter_upwards [ae_all_iff.mpr (fun j =>
    (Flat.future σ P Q).quasiMeasurePreserving.ae (Flat.initial hP (x j)))] with w hw
  have hu : Tendsto (fun k (j : Fin n) => Profiles.evolve (short k) (w.1.1,w.2) (x j))
      atTop (𝓝 (fun j => w.1.1 (x j))) := tendsto_pi_nhds.mpr hw
  exact probe_limit (f := fun k => Flat.bridge t (short k) w)
    (g := against t w.1) hu tendsto_const_nhds

/-- Agreement of the joint law of the Brownian input and the entire evolved profile. -/
theorem agreement (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.AveragedMany σ P Q) (t : Time) :
    Agreement σ P Q t := by
  refine Tests.agreement ?_ (Flat.pinned hP)
  intro n m α x β z h
  exact tendsto_nhds_unique_of_eventuallyEq (left_limit P hQ t α x β z)
    (right_limit hP ha t h x z) ((Flat.short_limit.eventually (gt_mem_nhds t.property)).mono
      (fun _ ht => swap hP hQ hs ha he h x z ht))

end
end KPZ.Transition
