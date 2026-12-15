module

public import KPZ.SelectedPaths.Arms.Levels

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A K : ℝ} {d : ℕ}

theorem mass_moment (ha : 0 < A) {Y : Ω → ℝ} (hy : Integrable Y μ) (d : ℕ) :
    ∑ j ∈ Finset.range d, scale A j*μ.real {ω | scale A j < Y ω} ≤
      2 * ∫ ω, |Y ω| ∂μ := by
  let Z := hy.aestronglyMeasurable.mk Y
  have heq : Y =ᵐ[μ] Z := hy.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable Z := hy.aestronglyMeasurable.measurable_mk
  let F (j : ℕ) (ω : Ω) := scale A j*Panels.bit (scale A j < Z ω)
  have he (j) : MeasurableSet {ω | scale A j < Z ω} := measurableSet_lt measurable_const hm
  have hi (j) (_ : j ∈ Finset.range d) : Integrable (F j) μ := by
    apply Integrable.const_mul
    rw [Panels.bit_indicator]
    exact (integrable_const _).indicator (he j)
  have hf := integral_mono_ae (integrable_finsetSum _ hi) (hy.abs.const_mul 2) (by
    filter_upwards [heq] with ω hω
    change (∑ j ∈ Finset.range d, F j ω) ≤ 2*|Y ω|
    rw [hω]
    exact (sum_levels ha (Z ω) d).1)
  rw [integral_finsetSum _ hi,integral_const_mul] at hf
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hf
  intro j _
  unfold F
  rw [integral_const_mul,Panels.bit_indicator,integral_indicator_one (he j)]
  apply congrArg (scale A j * ·)
  apply measureReal_congr
  filter_upwards [heq] with ω hω
  simp only [hω]

theorem mass_budget (ha : 0 < A) {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (hy : ∀ i, Integrable (Y i) μ) (hk : ∑ i, (∫ ω, |Y i ω| ∂μ) ≤ K) :
    Budget A K d (fun u => ∑ i, μ.real {ω | u < Y i ω}) := by
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg,?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum fun i _ => mass_moment ha (hy i) d).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hk (by norm_num)

open Tests

variable {g : Grid} {C : ℕ → Setup} {n : ℕ → ℕ} {w : ℕ → ℝ} {ζ : ℝ}

theorem clip (h : Abrupt g C n w) (he : Estimates g C)
    (hζ : 0 < ζ) (M₀ K A : ℝ) :
    ∃ k d : ℕ, M₀ < (2:ℝ)^k ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ i : ℕ in atTop, ∀ c : Setup,
        c.f = (C i).f.mul m → c.Λ = (C i).Λ → (C i).β ≤ A*c.β →
        ∀ {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ),
          (∀ l, Integrable (Y l) μ) → (∑ l, (∫ ω, |Y l ω| ∂μ) ≤ K) →
          ∃ j < d, let B := (2:ℝ)^(k+j)
                   clipMean g c B ≤ ζ ∧ B * ∑ l, μ.real {ω | B < Y l ω} ≤ ζ := by
  have hint : ∀ᶠ i in atTop, |pace (C i)*g.speed| < ((C i).Λ:ℝ)^10 :=
    Eventually.of_forall fun i => by simpa using h.interior i (δ := 0) le_rfl (by norm_num)
  have hc (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, penalty (C i) g.speed ≤ ε :=
    h.vanishes.eventually (ge_mem_nhds hε)
  obtain ⟨k,d,hk,hd⟩ := dyadic he hint hc hζ M₀ K A
  refine ⟨k,d,hk,?_⟩
  filter_upwards [hd,eventually_gt_atTop 0] with m hm hm'
  filter_upwards [hm,h.second_frame] with i hi hf c hfr hΛ hb ι _ Ω _ μ _ Y hy hK
  exact hi c (hf m hm' c hΛ hfr) hfr hΛ hb _ (mass_budget (by positivity) hy hK)

end
end KPZ.SelectedPaths.Arms
