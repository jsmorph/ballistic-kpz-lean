module

public import KPZ.Transition.Balance
public import KPZ.Flat.Average

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
open Flat (Growth Adjoint Double bridge narrow scale)
open TiltLaw (more)
noncomputable section

variable {n m : ℕ} {α x : Fin n → ℝ} {β z : Fin m → ℝ} {σ : LineLaw} {P Q : FieldLaw}
  {s t : Time} {ρ : ProbabilityMeasure ℝ}

def correlation (σ : LineLaw) (P Q : FieldLaw) (α x : Fin n → ℝ)
    (β z : Fin m → ℝ) (s t : Time) (W : ℝ) :=
  ∫ w, probe α x β z W (bridge s t w) ∂((σ.prod Q).prod P : Measure Double)

private theorem small_step (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.AveragedMany σ P Q) (hr : Jump.Averaging ρ)
    (h : (∑ j, α j) + ∑ i, β i = 0) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    Flat.SmallStep (fun s t => ∫ W, correlation σ P Q α x β z s t W ∂(ρ : Measure ℝ)) := by
  intro a b h₀ ε hε
  obtain ⟨η,hη,hu⟩ := he α x β z h ρ hr a b h₀ ε hε
  refine ⟨η,hη,fun τ s t ht h₁ h₂ => ?_⟩
  have hl : Jump.pairingMany σ P Q P ρ τ s t α x β z =
      ∫ W, correlation σ P Q α x β z s (more τ t) W ∂(ρ : Measure ℝ) :=
    integral_congr_ae (ae_of_all _ fun W =>
      ((Flat.forward_law hP hs Q τ s t).comp (continuous_probe α x β z W).measurable).integral_eq)
  have hr' : Jump.pairingMany σ Q Q P ρ τ s t α x β z =
      ∫ W, correlation σ P Q α x β z (more τ s) t W ∂(ρ : Measure ℝ) :=
    integral_congr_ae (ae_of_all _ fun W =>
      ((adjoint_probe ha hP hQ hs h x z W τ s t).trans
        ((Flat.backward_law hQ hs P τ s t).comp (continuous_probe α x β z W).measurable)).integral_eq)
  simpa only [hl,hr'] using hu τ s t ht h₁ h₂

private theorem narrow_limit (σ : LineLaw) (P Q : FieldLaw)
    (α x : Fin n → ℝ) (β z : Fin m → ℝ) (s t : Time) :
    Tendsto (fun k => ∫ W, correlation σ P Q α x β z s t W ∂(narrow k : Measure ℝ))
      atTop (𝓝 (correlation σ P Q α x β z s t 0)) := by
  let g := correlation σ P Q α x β z s t
  have hb (W : ℝ) : ‖g W‖ ≤ 1 := by
    simpa [g,correlation] using norm_integral_le_of_norm_le_const (C := 1)
      (μ := ((σ.prod Q).prod P : Measure Double))
      (f := fun w => probe α x β z W (bridge s t w))
      (ae_of_all _ fun _ => (Jump.norm_vectorCharacter _ _ _ _).le)
  have hg : Continuous g := by
    apply continuous_of_dominated (bound := fun _ => 1)
    · exact fun _ => ((continuous_probe _ _ _ _ _).measurable.comp
        (Flat.measurable_bridge _ _)).aestronglyMeasurable
    · exact fun _ => ae_of_all _ fun _ => (Jump.norm_vectorCharacter _ _ _ _).le
    · exact integrable_const _
    refine ae_of_all _ fun w => ?_
    unfold probe Jump.vectorCharacter
    fun_prop
  have he (k : ℕ) : (∫ W, g W ∂(narrow k : Measure ℝ)) =
      ∫ W, g (scale k*W) ∂(Flat.unit : Measure ℝ) := by
    rw [narrow,ProbabilityMeasure.toMeasure_map,integral_map (by fun_prop)
      hg.measurable.aestronglyMeasurable]
  change Tendsto (fun k => ∫ W, g W ∂(narrow k : Measure ℝ)) _ _
  simp_rw [he]
  have ht := tendsto_integral_of_dominated_convergence (μ := (Flat.unit : Measure ℝ))
    (F := fun k W => g (scale k*W)) (f := fun _ => g 0) (fun _ => 1)
    (by fun_prop) (integrable_const _) (fun _ => ae_of_all _ fun _ => hb _)
    (ae_of_all _ fun W => (hg.tendsto 0).comp (by simpa using Flat.scale_limit.mul_const W))
  simpa using ht

theorem swap (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.AveragedMany σ P Q)
    (h : (∑ j, α j) + ∑ i, β i = 0) (x : Fin n → ℝ) (z : Fin m → ℝ)
    (hab : s.val < t.val) :
    correlation σ P Q α x β z s t 0 = correlation σ P Q α x β z t s 0 :=
  tendsto_nhds_unique_of_eventuallyEq (narrow_limit σ P Q α x β z s t)
    (narrow_limit σ P Q α x β z t s) (Eventually.of_forall fun k =>
      (small_step hP hQ hs ha he (Flat.narrow_averaging k) h x z).swap hab)

end
end KPZ.Transition
