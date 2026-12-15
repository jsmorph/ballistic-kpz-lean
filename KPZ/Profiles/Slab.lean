module

public import KPZ.Profiles.Increment
public import KPZ.Profiles.Localization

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

def past (s : ℝ≥0) (P : Sample) := P.2 (-(s:ℝ),0)

def slab (s : ℝ≥0) (P : Sample) : Profile × Slice :=
  (P.1,reverse (past s P))

def pastState (s : ℝ≥0) (z : Trajectory) : Profile × Slice :=
  (state (-(s:ℝ)) z,noise z (-(s:ℝ),0))

def centeredFlow (s : ℝ≥0) (y : ℤ) (q : Profile × Slice) :=
  (flow (pin q.1) q.2 y:ℝ) - speed*s

def output (n k : ℕ) (y : ℤ) (P : Sample) : ℝ :=
  centeredFlow k y (slab k P) / beta n

def freeOutput (n k : ℕ) (P : Sample) : ℝ := flat k (past k P) / beta n

theorem past_clock (s : ℝ≥0) :
    MeasurePreserving (fun ξ : Timeline => ξ (-(s:ℝ),0)) process (clocks s) := by
  simpa only [duration,zero_sub,neg_neg,Real.toNNReal_coe] using clock_law (-(s:ℝ)) 0

theorem past_law (ρ : ProbabilityMeasure Profile) (s : ℝ≥0) :
    MeasurePreserving (past s) (initial ρ) (clocks s) :=
  (past_clock s).comp measurePreserving_snd

theorem slab_law (ρ : ProbabilityMeasure Profile) (s : ℝ≥0) :
    MeasurePreserving (slab s) (initial ρ) ((ρ : Measure Profile).prod (clocks s)) :=
  (MeasurePreserving.id _).prod ((reverse_clocks s).comp (past_clock s))

theorem reverse_slab (s : ℝ≥0) (P : Sample) : reverse (slab s P).2 = past s P := by
  funext B
  simp [slab,reverse]

theorem pastState_law (hρ : StationarySlopes ρ) (s : ℝ≥0) :
    MeasurePreserving (pastState s) (joint hρ) ((ρ : Measure Profile).prod (clocks s)) := by
  simpa only [duration,zero_sub,neg_neg,Real.toNNReal_coe] using!
    state_clocks hρ (neg_nonpos.mpr s.coe_nonneg)

theorem pastState_flow (hρ : StationarySlopes ρ) (s : ℝ≥0) :
    ∀ᵐ z ∂joint hρ, ∀ y : ℤ, centeredFlow s y (pastState s z) =
      H 0 y z - H (-s) 0 z := by
  filter_upwards [H_step hρ (neg_nonpos.mpr s.coe_nonneg)] with z hz y
  rw [hz]
  simp [centeredFlow,pastState]

@[fun_prop]
theorem measurable_centeredFlow (s : ℝ≥0) (y : ℤ) : Measurable (centeredFlow s y) :=
  ((continuous_coordinate y).measurable.comp (measurable_flow.comp
    ((continuous_pin.measurable.comp measurable_fst).prodMk measurable_snd))).sub measurable_const

@[fun_prop]
theorem measurable_past (s : ℝ≥0) : Measurable (past s) :=
  (past_clock s).measurable.comp measurable_snd

@[fun_prop]
theorem measurable_slab (s : ℝ≥0) : Measurable (slab s) :=
  measurable_fst.prodMk (measurable_reverse.comp (measurable_past s))

@[fun_prop]
theorem measurable_output (n k : ℕ) (y : ℤ) : Measurable (output n k y) :=
  ((measurable_centeredFlow _ _).comp (measurable_slab _)).div_const _

@[fun_prop]
theorem measurable_freeOutput (n k : ℕ) : Measurable (freeOutput n k) :=
  ((measurable_flat _).comp (measurable_past _)).div_const _

def fresh (s : ℝ≥0) (P : Sample) := advance (slab s P).1 (slab s P).2

theorem fresh_law (hρ : StationarySlopes ρ) (s : ℝ≥0) :
    MeasurePreserving (fresh s) (initial ρ) (ρ : Measure Profile) :=
  (hρ.stationary s).comp (slab_law ρ s)

theorem output_diff (hn : 0 < n) (k : ℕ) (y : ℝ) (P : Sample) :
    output n k (position n y) P - output n k 0 P = scaled n (fresh k P) (point n y) := by
  rw [point,scaled_grid hn]
  simp only [output,centeredFlow,value,fresh,advance,pin_gradient,Int.cast_sub]
  ring

theorem output_mean (hρ : StationarySlopes ρ) (n k : ℕ) :
    (∫ P, output n k 0 P ∂initial ρ) = 0 := by
  unfold output
  rw [integral_div,integral_preserving (slab_law _ _) (measurable_centeredFlow _ _),
    ← integral_preserving (pastState_law hρ _) (measurable_centeredFlow _ _)]
  have he : centeredFlow k 0 ∘ pastState k =ᵐ[joint hρ]
      fun z => H 0 0 z - H (-(k:ℝ≥0)) 0 z :=
    (pastState_flow hρ k).mono (fun _ h => h _)
  rw [show (∫ z, centeredFlow k 0 (pastState k z) ∂joint hρ) =
    ∫ z, H 0 0 z - H (-(k:ℝ≥0)) 0 z ∂joint hρ from integral_congr_ae he,
    (increment_centered hρ _ _ _ _).2,zero_div]

theorem freeOutput_mean (hu : BetaUpperGrowth) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ProbabilityMeasure Profile, ∀ n k : ℕ, 0 < k →
      (∫ P, freeOutput n k P ∂initial ρ) ≤ -c * (beta k / beta n) := by
  obtain ⟨c,hc,h⟩ := HeightMoments.mean_lower hu
  refine ⟨c,hc,fun ρ n k hk => ?_⟩
  unfold freeOutput
  rw [integral_div,integral_preserving (past_law _ _) (measurable_flat _),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (beta_pos _).le
  unfold flat
  rw [integral_sub (HeightMoments.free_range.integrable _) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  linarith only [h k (by exact_mod_cast hk) _ HeightMoments.free_range]

end
end KPZ.Profiles
