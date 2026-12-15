module

public import KPZ.Profiles.Distribution

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

variable {p₁ : Pair} {F : Intrinsic.Passage} {f : Line}

open Comparison.Endpoint
variable {P : Sample} {w : Profile} {ω : Slice}

theorem output_bound (hρ : StationarySlopes ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < k →
      NormBound (initial ρ) (output n k 0) 2 (C*(beta k/beta n)) := by
  obtain ⟨C,hC,h⟩ := (stationary_intrinsic hρ).2 1 le_rfl 2 (by norm_num) (by norm_num)
  refine ⟨C,hC,fun n k hk => ?_⟩
  obtain ⟨_,h₁,h₂⟩ := h k (by exact_mod_cast hk)
  have hu : NormBound (joint hρ)
      (fun z => H 0 0 z - H (-(k:ℝ≥0)) 0 z) 2 (C*beta k) :=
    ⟨h₁,(le_add_of_nonneg_left lpNorm_nonneg).trans h₂⟩
  have h₃ : NormBound (joint hρ) (centeredFlow k 0 ∘ pastState k) 2 (C*beta k) :=
    hu.congr ((pastState_flow hρ k).mono fun _ h => (h 0).symm)
  have hm := (measurable_centeredFlow k 0).aestronglyMeasurable
    (μ := (joint hρ).map (pastState k))
  have hw := pastState_law hρ k
  have h₄ : NormBound ((ρ : Measure Profile).prod (clocks k)) (centeredFlow k 0) 2
      (C*beta k) := by
    rw [← hw.map_eq]
    refine ⟨(memLp_map_measure_iff hm hw.measurable.aemeasurable).mpr h₃.finite,?_⟩
    rw [← toReal_eLpNorm,eLpNorm_map_measure hm hw.measurable.aemeasurable,toReal_eLpNorm]
    exact h₃.bound
  have he := (h₄.comp (slab_law _ _)).const_mul (inv_nonneg.mpr (beta_pos n).le)
  rw [show C*(beta k / beta n) = (beta n)⁻¹*(C*beta k) by ring]
  exact he.congr (Eventually.of_forall fun _ => (div_eq_inv_mul _ _).symm)

theorem free_bound (ρ : ProbabilityMeasure Profile) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < k →
      NormBound (initial ρ) (freeOutput n k) 2 (C*(beta k/beta n)) := by
  obtain ⟨C,hC,h⟩ := flat_bound
  refine ⟨C,hC,fun n k hk => ?_⟩
  have he := ((h k (by exact_mod_cast hk)).comp (past_law ρ k)).const_mul
    (inv_nonneg.mpr (beta_pos n).le)
  rw [show C*(beta k / beta n) = (beta n)⁻¹*(C*beta k) by ring]
  exact he.congr (Eventually.of_forall fun _ => (div_eq_inv_mul _ _).symm)

theorem converge_mean (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time)
    {X : ℕ → ℕ → Sample → ℝ} {Z : Pair → ℝ} (hC : 0 < C)
    (hb : ∀ n k : ℕ, 0 < k → NormBound (initial ρ) (X n k) 2 (C*(beta k/beta n)))
    (he : TendstoInDistribution (fun j => X (κ j) (steps (κ j) τ)) atTop Z
      (fun _ => initial ρ) (σ.prod ν : Measure Pair)) :
    Integrable Z (σ.prod ν : Measure Pair) ∧
    Tendsto (fun j => ∫ P, X (κ j) (steps (κ j) τ) P ∂initial ρ)
      atTop (𝓝 (∫ p₁, Z p₁ ∂(σ.prod ν : Measure Pair))) := by
  have h : ∀ᶠ j in atTop, NormBound (initial ρ) (X (κ j) (steps (κ j) τ)) 2
      (C*(A₀ τ+1)) := by
    filter_upwards [(hl.steps_large τ).eventually_gt_atTop 0,
      (hl.rounded τ amplitude hl.height).eventually_lt_const
        (show A₀ τ < A₀ τ+1 by linarith)] with j hj hh
    exact (hb _ _ hj).mono (mul_le_mul_of_nonneg_left hh.le hC.le)
  have hi := h.mono fun _ h => h.square_integral
  exact ⟨((memLp_two_iff_integrable_sq he.aemeasurable_limit.aestronglyMeasurable).mpr
    (weak_second_moment he hi).1).integrable (by norm_num),weak_mean he hi⟩

theorem zero_current (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) :
    Integrable (fun p₁ => evolve τ p₁ 0) (σ.prod ν : Measure Pair) ∧
      (∫ p₁, evolve τ p₁ 0 ∂(σ.prod ν : Measure Pair)) = 0 := by
  obtain ⟨C,hC,h⟩ := output_bound hρ
  obtain ⟨hi,ht⟩ := converge_mean hl τ (X := fun n k => output n k 0) hC h
    (current_distribution hρ hl τ)
  exact ⟨hi,tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun _ => (output_mean hρ _ _).symm))⟩

theorem flat_current (hρ : StationarySlopes ρ) (hu : BetaUpperGrowth) :
    ∃ c : ℝ, 0 < c ∧ ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw},
      Converges ρ κ A₀ W₀ σ ν → ∀ τ : Time,
      Integrable (fun p₁ => evolve τ (flatten p₁) 0) (σ.prod ν : Measure Pair) ∧
      (∫ p₁, evolve τ (flatten p₁) 0 ∂(σ.prod ν : Measure Pair)) ≤ -c*A₀ τ := by
  obtain ⟨c,hc,h⟩ := freeOutput_mean hu
  obtain ⟨C,hC,hb⟩ := free_bound ρ
  refine ⟨c,hc,fun {κ A₀ W₀ σ ν} hl τ => ?_⟩
  obtain ⟨hi,ht⟩ := converge_mean hl τ hC hb (free_distribution hρ hl τ)
  exact ⟨hi,le_of_tendsto_of_tendsto ht ((hl.rounded τ amplitude hl.height).const_mul (-c))
    (((hl.steps_large τ).eventually_gt_atTop 0).mono fun j hj => h ρ (κ j) _ hj)⟩

end
end KPZ.Profiles
