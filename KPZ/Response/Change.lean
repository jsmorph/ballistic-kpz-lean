module

public import KPZ.Response.Swap
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Trials

open scoped Classical

open scoped ENNReal

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {W : Ω → ℝ} {S T U : Set Ω} {C p : ℝ}

/-- A change with density at most C takes S to T with conditional probability
at least p, preserving W on that event. -/
theorem change_mass (hW : Measurable W) [IsFiniteMeasure (weighted μ W)]
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hC : 0 ≤ C) (hp : 0 < p)
    {τ : Ω × Ξ → Ω} (hm : Measurable τ)
    (hd : (μ.prod ν).map τ ≤ ENNReal.ofReal C • μ)
    (hs : ∀ᵐ ω ∂μ, ω ∈ S → p ≤ ν.real {ξ | τ (ω,ξ) ∈ T ∧ W (τ (ω,ξ)) = W ω}) :
    (weighted μ W).real S ≤ C / p * (weighted μ W).real T := by
  let w := fun ω => ENNReal.ofReal (W ω)
  let f := T.indicator w
  have hf : Measurable f := hW.ennreal_ofReal.indicator hT
  have hL : ENNReal.ofReal p * weighted μ W S ≤ ∫⁻ ω, f ω ∂(μ.prod ν).map τ := by
    rw [weighted,withDensity_apply _ hS,← lintegral_indicator hS,
      ← lintegral_const_mul _ (hW.ennreal_ofReal.indicator hS),
      lintegral_map hf hm,lintegral_prod (fun a => f (τ a)) (hf.comp hm).aemeasurable]
    refine lintegral_mono_ae (hs.mono fun ω hω => ?_)
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h,mul_comm]
      let E := {ξ | τ (ω,ξ) ∈ T ∧ W (τ (ω,ξ)) = W ω}
      have he : ENNReal.ofReal p ≤ ν E :=
        (ENNReal.ofReal_mono (hω h)).trans_eq ofReal_measureReal
      have hmeas : Measurable (fun ξ => f (τ (ω,ξ))) :=
        (hf.comp hm).comp (measurable_const.prodMk measurable_id)
      refine (mul_le_mul_right he _).trans ?_
      rw [← setLIntegral_const]
      refine (setLIntegral_mono hmeas ?_).trans (setLIntegral_le_lintegral E _)
      intro ξ hξ
      change ENNReal.ofReal (W ω) ≤ T.indicator w (τ (ω,ξ))
      rw [Set.indicator_of_mem hξ.1]
      exact le_of_eq (congrArg ENNReal.ofReal hξ.2.symm)
    · rw [Set.indicator_of_notMem h,mul_zero]
      exact bot_le
  have hR : ENNReal.ofReal p * weighted μ W S ≤ ENNReal.ofReal C * weighted μ W T := by
    refine hL.trans ((lintegral_mono' hd le_rfl).trans_eq ?_)
    rw [lintegral_smul_measure,smul_eq_mul,weighted,withDensity_apply _ hT,
      ← lintegral_indicator hT]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hR
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal hC] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  exact h

variable {ι : Type} [LinearOrder ι] [Fintype ι] {G L : ι → Set Ω}

def earlier (G L : ι → Set Ω) (i : ι) (ω ω' : Ω) : Prop :=
  ∀ j < i, (ω' ∈ G j ↔ ω ∈ G j) ∧ (ω' ∈ L j ↔ ω ∈ L j)

omit [MeasurableSpace Ω] in
private theorem earlier_before {i : ι} {ω ω' : Ω} (h : earlier G L i ω ω') :
    before (wait G L) i ω' = before (wait G L) i ω := by
  unfold before
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hj : j < i
  · simp only [hj,and_true,wait,Set.mem_inter_iff,Set.mem_ofPred_eq,(h j hj).2]
    exact and_congr_right fun _ => forall_congr' fun l =>
      forall_congr' fun hl => not_congr (h l (lt_of_le_of_lt hl hj)).1
  · simp [hj]

/-- The bounded-density change at an opportunity preserves the weight and
all preceding tests when it succeeds. -/
def Changes (μ : Measure Ω) (G L : ι → Set Ω) (U : Set Ω) (W : Ω → ℝ) (C p : ℝ) : Prop :=
  ∀ i, ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (τ : Ω × X → Ω), Measurable τ ∧ (μ.prod ν).map τ ≤ ENNReal.ofReal C • μ ∧
    ∀ᵐ ω ∂μ, ω ∈ U ∩ L i →
      p ≤ ν.real {ξ | τ (ω,ξ) ∈ G i ∧ W (τ (ω,ξ)) = W ω ∧ earlier G L i ω (τ (ω,ξ))}

theorem Changes.forcing (h : Changes μ G L U W C p)
    [IsFiniteMeasure (weighted μ W)] (hW : Measurable W)
    (hU : MeasurableSet U) (hG : ∀ i, MeasurableSet (G i)) (hL : ∀ i, MeasurableSet (L i))
    (hC : 0 ≤ C) (hp : 0 < p) :
    Forcing (weighted μ W) G L U (C/p) := by
  intro i r
  obtain ⟨X,_,η,hη,τ,hm,hd,hs⟩ := h i
  have hw := measurable_wait hG hL
  have hr : MeasurableSet {ω | before (wait G L) i ω = r} :=
    measurableSet_eq_fun (measurable_before hw i) measurable_const
  refine change_mass hW ((hU.inter (hw i)).inter hr) ((measurable_first hG i).inter hr)
    hC hp hm hd (hs.mono fun ω hω he => ?_)
  refine (hω ⟨he.1.1,he.1.2.1⟩).trans (measureReal_mono ?_)
  intro ξ hξ
  refine ⟨⟨⟨hξ.1,fun j hj hj' => ?_⟩,(earlier_before hξ.2.2).trans he.2⟩,hξ.2.1⟩
  exact he.1.2.2 j hj.le ((hξ.2.2 j hj).1.mp hj')

/-- The success and opportunity events at each eligible radius,
grouped in n blocks with B choices per block. -/
structure Tests (μ : Measure Ω) (H W : Ω → ℝ) (n B : ℕ) (C p : ℝ) where
  safe : Set Ω
  success : Fin n → Fin B → Set Ω
  opportunity : Fin n → Fin B → Set Ω
  measurable_safe : MeasurableSet safe
  measurable_success : ∀ i j, MeasurableSet (success i j)
  measurable_opportunity : ∀ i j, MeasurableSet (opportunity i j)
  frequency : ∀ ω ∈ safe, 4 * misses opportunity ω ≤ n * B
  swaps : ∀ s, Swaps μ (select success s) H
  changes : ∀ s, Changes μ (select success s) (select opportunity s) safe W C p

theorem Tests.bound {H : Ω → ℝ} {n B k : ℕ} (t : Tests μ H W n B C p)
    (hC : 0 ≤ C) (hp : 0 < p) (hB : 0 < B) (hn : 3*k ≤ n)
    (hH : Integrable H μ) (hm : Measurable W) (hW : Integrable W μ)
    (hb : ∀ᵐ ω ∂μ, |H ω| ≤ W ω) :
    |∫ ω, H ω ∂μ| ≤ 2 * (weighted μ W).real t.safeᶜ +
      (((C/p) / (1+C/p))^k + exp (-(k:ℝ)/4)) * (weighted μ W).real Set.univ := by
  have hf := weighted_finite hW (hb.mono fun _ h => (abs_nonneg _).trans h)
  have hc (s) := (t.changes s).forcing hm t.measurable_safe
    (fun i => t.measurable_success i (s i)) (fun i => t.measurable_opportunity i (s i)) hC hp
  obtain ⟨s,hs⟩ := select_failure hB hn t.measurable_safe t.measurable_success
    t.measurable_opportunity t.frequency (div_nonneg hC hp.le) hc
  exact (swap_bound (fun i => t.measurable_success i (s i)) (t.swaps s) hH hW hb).trans hs

end Trials

end Response

end
end KPZ
