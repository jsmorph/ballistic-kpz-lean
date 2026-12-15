module

public import KPZ.MarkedRows.Layers
public import KPZ.MarkedRows.Mean

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Real

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Table n} {A d : ℝ}

theorem layerCost_measurable (hm : Measurable Y) (m : ℕ) (d : ℝ) (k : ℕ) :
    Measurable (fun ω => layerCost m d (Y ω) k) :=
  measurable_const.mul (((measurable_partition _ _ _ _).comp hm).log)

theorem layerCost_mean (hd : 0 < d) (hd' : d ≤ 1) (hA : 0 ≤ A)
    (m k : ℕ) (h : Rare μ Y (level k) (A*exp (-(level k)))) :
    Integrable (fun ω => layerCost m d (Y ω) k) μ ∧
    (∫ ω, layerCost m d (Y ω) k ∂μ) ≤ mass m k * (4*exp 1*A/d*n) := by
  obtain ⟨hb,hb'⟩ := penalty hd hd' k
  obtain ⟨hi,he⟩ := h.log_mean hb hb' (by positivity) 0
  unfold layerCost
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left he (price_pos m k).le).trans_eq
  have hk : exp (-(level k)) = scale k ^ 2 := by
    unfold scale
    rw [sq,← exp_add,add_halves]
  rw [hk,mass]
  have hs := scale_pos k
  field_simp

theorem cost_mean (hd : 0 < d) (hd' : d ≤ 1) (hA : 0 ≤ A) (m : ℕ)
    (h : ∀ k, Rare μ Y (level k) (A*exp (-(level k)))) :
    Integrable (fun ω => ∑' k, layerCost m d (Y ω) k) μ ∧
    (∫ ω, ∑' k, layerCost m d (Y ω) k ∂μ) ≤ (∑' k, mass m k) * (4*exp 1*A/d*n) ∧
    ∀ᵐ ω ∂μ, Summable (layerCost m d (Y ω)) := by
  have hc (k) := layerCost_mean hd hd' hA m k (h k)
  rw [← tsum_mul_right]
  exact series (layerCost_measurable (h 0).measurable m d)
    (fun _ _ => layerCost_nonneg _ _ _ _) (fun k => (hc k).1) (fun k => (hc k).2)
    ((mass_summable m).mul_right _)

theorem choose_penalty {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d * (∑' k, mass m k) ≤ ε := by
  let S := ∑' k, mass m k
  have hS : 0 < S := (mass_pos m 0).trans_le
    ((mass_summable m).le_tsum 0 (fun _ _ => (mass_pos _ _).le))
  exact ⟨min 1 (ε/S),lt_min zero_lt_one (div_pos hε hS),min_le_left _ _,
    (le_div_iff₀ hS).mp (min_le_right _ _)⟩

end
end KPZ.MarkedRows
