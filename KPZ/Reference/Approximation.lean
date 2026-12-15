module

public import KPZ.Reference.Tight

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

abbrev Realization := (ℕ → Environment) × Passage
abbrev Draw := (Row × Line) × Realization

def MeanFloor (τ : Time) := ∀ y : ℚ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
  -C ≤ ∫ z, kernel τ.val y n z 0 ∂field

structure Coupled (Q : FieldLaw) (τ : Time) (γ : ProbabilityMeasure Realization) : Prop where
  lattice : ∀ n, MeasurePreserving (fun v => v.1 n) (γ : Measure Realization) field
  landscape : MeasurePreserving Prod.snd (γ : Measure Realization) Q
  limit : ∀ᵐ v ∂(γ : Measure Realization), KernelLimit τ v.1 v.2

def Approximation (Q : FieldLaw) :=
  ∀ τ : Time, MeanFloor τ ∧ ∃ γ : ProbabilityMeasure Realization, Coupled Q τ γ

variable {γ : ProbabilityMeasure Realization}

def draws (σ : LineLaw) (γ : ProbabilityMeasure Realization) : Measure Draw :=
  ((iid (expMeasure 1)).prod (σ : Measure Line)).prod (γ : Measure Realization)

instance (σ : LineLaw) (γ : ProbabilityMeasure Realization) :
    IsProbabilityMeasure (draws σ γ) := by unfold draws; infer_instance

def discrete (p : ℝ) (n : ℕ) (w : Draw) :=
  trial p n w.1.1 w.1.2 w.2.1

def limiting (w : Draw) : Pair := (w.1.2,w.2.2)

@[fun_prop] theorem measurable_discrete (p : ℝ) (n : ℕ) : Measurable (discrete p n) :=
  ((measurable_sample _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))

theorem Coupled.discrete_law (h : Coupled Q τ γ) (hb : Brownian.Law σ 2) (p : ℝ)
    {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (discrete p n) (draws σ γ) (process (rate p n)) :=
  (sample_law hb (rate p n) (by positivity : (0:ℝ) < 2*n)).prod (h.lattice n)

theorem Coupled.limiting_law (h : Coupled Q τ γ) (σ : LineLaw) :
    MeasurePreserving limiting (draws σ γ) (σ.prod Q : Measure Pair) :=
  (measurePreserving_snd (μ := iid (expMeasure 1)) (ν := (σ : Measure Line))).prod h.landscape

theorem pinned (h : Brownian.Law σ 2) : Flat.Pinned σ := by
  have hm : MemLp (fun f : Line => f 0) 2 (σ : Measure Line) :=
    (h.gaussian.hasGaussianLaw_eval _).memLp (by norm_num)
  have hv := h.cov 0 0
  rw [covariance_self hm.aemeasurable] at hv
  simp only [sub_self,abs_zero,add_zero,mul_zero] at hv
  have ht := ae_eq_integral_of_variance_eq_zero hm hv
  rw [h.centered] at ht
  exact ht

theorem input_coordinates (h : Brownian.Law σ 2) (γ : ProbabilityMeasure Realization)
    (τ : Time) (p : ℝ) :
    ∀ᵐ w ∂draws σ γ, Tendsto (fun n => (observe τ.val n (discrete p n w)).1)
      atTop (𝓝 (limitPair τ p (limiting w)).1) := by
  have hx : ∀ᵐ w ∂draws σ γ, Regular w.1.1 :=
    (measurePreserving_fst.comp measurePreserving_fst).quasiMeasurePreserving.ae regular_ae
  have hf : ∀ᵐ w ∂draws σ γ, w.1.2 0 = 0 :=
    (measurePreserving_snd.comp measurePreserving_fst).quasiMeasurePreserving.ae (pinned h)
  filter_upwards [hx,hf] with w hw hz
  refine tendsto_pi_nhds.mpr fun q => ?_
  have ht := hw.input_limit p w.1.2 (j := site q) tendsto_id (site_limit q)
  rw [hz,sub_zero] at ht
  simp only [observe_fst]
  exact ht

end
end KPZ.Reference
