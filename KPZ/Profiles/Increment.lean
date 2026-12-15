module

public import KPZ.Profiles.Mean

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

def recenter (u : ℝ) (f : Line) : Line :=
  ⟨fun x => f (x+u) - f u,by fun_prop⟩

@[fun_prop]
theorem continuous_recenter : Continuous (fun p : ℝ × Line => recenter p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.snd.eval (continuous_snd.add continuous_fst.fst)).sub
    (continuous_fst.snd.eval continuous_fst.fst)

@[fun_prop]
theorem continuous_recenter_left (u : ℝ) : Continuous (recenter u) :=
  continuous_recenter.comp (continuous_const.prodMk continuous_id)

theorem scaled_shift (hn : 0 < n) (i : ℤ) (w : Profile) :
    recenter ((i:ℝ)/spatialWidth n) (scaled n w) = scaled n (shift i w) := by
  ext x
  change scaled n w (x + (i:ℝ)/spatialWidth n) - scaled n w _ = _
  rw [scaled_grid hn]
  have hw := spatialWidth_pos (Nat.cast_pos.mpr hn)
  simp only [scaled,ContinuousMap.coe_mk,mul_add,mul_div_cancel₀ _ hw.ne',
    line,Int.floor_add_intCast,Int.fract_add_intCast,coord,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,value,pin_shift,Int.cast_sub]
  rw [add_right_comm _ i 1]
  ring

theorem increments (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (u : ℝ) :
    MeasurePreserving (recenter u) (σ : Measure Line) σ := by
  let := TopologicalSpace.metrizableSpaceMetric Line
  have he := moving hl.profile (fun _ => scaled_law _ _)
    (⟨fun p => recenter p.1 p.2,continuous_recenter⟩ : C(ℝ × Line,Line)) (hl.point u)
  have h := tendsto_nhds_unique he.tendsto (hl.profile.congr' (by
    filter_upwards [hl.positive] with j hj
    apply ProbabilityMeasure.toMeasure_injective
    exact (((scaled_law ρ (κ j)).comp (hρ.translation (position (κ j) u))).map_eq.symm.trans
      (Measure.map_congr (Eventually.of_forall fun w => (scaled_shift hj (position (κ j) u) w).symm)))))
  exact ⟨(continuous_recenter_left _).measurable,congrArg
    (fun ν : LineLaw => (ν : Measure Line)) h⟩

theorem pinned (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∀ᵐ f ∂(σ : Measure Line), f 0 = 0 := by
  have h := mean_abs hρ hl (tendsto_const_nhds (x := 0))
  have he : (∫ f, |f 0| ∂(σ : Measure Line)) = 0 :=
    tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => by simp))
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    (centered hρ hl 0).1.abs).mp he
  exact hz.mono fun f hf => abs_eq_zero.mp hf

end
end KPZ.Profiles
