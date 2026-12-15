module

public import KPZ.Profiles.Compact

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

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem compare_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Z : Ω → Y}
    (f : BoundedContinuousFunction Y ℝ) (hx : Measurable X) (hz : Measurable Z)
    (h : Except μ δ (fun ω => Z ω = X ω)) :
    dist (∫ ω, f (X ω) ∂μ) (∫ ω, f (Z ω) ∂μ) ≤ 2*‖f‖*δ := by
  have hi (g : Ω → Y) (hg : Measurable g) : Integrable (fun ω => f (g ω)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp hg).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  rw [dist_eq_norm,← integral_sub (hi X hx) (hi Z hz)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω | ¬Z ω = X ω}) (by
    intro ω hp
    rw [show Z ω = X ω from by_contra hp,sub_self])]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*‖f‖))
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro ω _
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))

theorem approximate (hl : Converges ρ κ A₀ W₀ σ ν)
    {D : Type*} [TopologicalSpace D] {z : ℕ → D} {d : D} (hd : Tendsto z atTop (𝓝 d))
    (g : ℕ → C(D × Pair,Y)) {X : ℕ → Sample → Y} {Z : Pair → Y}
    (hx : ∀ j, Measurable (X j)) (hz : Measurable Z)
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ᶠ j in atTop, Except (initial ρ) δ
      (fun P => g m (z j,rewind (sample (κ j) P)) = X j P))
    (hb : ∀ᵐ p₁ ∂(σ.prod ν : Measure Pair), ∀ᶠ m : ℕ in atTop, g m (d,p₁) = Z p₁) :
    TendstoInDistribution X atTop Z (fun _ => initial ρ) (σ.prod ν : Measure Pair) := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun j => (hx j).aemeasurable) hz.aemeasurable).mpr
  intro f
  have ht : Tendsto (fun m => ∫ p₁, f (g m (d,p₁)) ∂(σ.prod ν : Measure Pair)) atTop
      (𝓝 (∫ p₁, f (Z p₁) ∂(σ.prod ν : Measure Pair))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun _ =>
      (f.continuous.comp (ContinuousMap.continuous _ |>.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    filter_upwards [hb] with p₁ h
    exact tendsto_const_nhds.congr' (h.mono fun _ hm => congrArg f hm.symm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  let δ := ε/3/(2*‖f‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : 2*‖f‖*δ < ε/3 := by
    have h : (2*‖f‖+1)*δ = ε/3 := mul_div_cancel₀ _ (by positivity)
    linarith only [h,hδ]
  obtain ⟨m,hm,hm'⟩ := ((ha δ hδ).and (Metric.tendsto_nhds.mp ht _ he)).exists
  let G : C(D × Pair,Y) :=
    ⟨fun z => g m (z.1,rewind z.2),by fun_prop⟩
  have hw := moving hl.pair (fun _ => sample_law _ _) G hd
  have hw' := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hw.forall_aemeasurable hw.aemeasurable_limit).mp hw f
  have hl' : (∫ p₁, f (G (d,p₁)) ∂(σ.prod ν : Measure Pair)) =
      ∫ p₁, f (g m (d,p₁)) ∂(σ.prod ν : Measure Pair) :=
    integral_preserving hl.rewind_law
      ((f.continuous.comp ((g m).curry d).continuous).measurable)
  rw [hl'] at hw'
  filter_upwards [hm,Metric.tendsto_nhds.mp hw' _ he] with j hj hj'
  have hg : Measurable (fun P => g m (z j,rewind (sample (κ j) P))) :=
    ((g m).curry (z j)).continuous.measurable.comp
      (continuous_rewind.measurable.comp (sample_law ρ _).measurable)
  have hh := compare_test f (hx j) hg hj
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (hh.trans_lt he') hj') hm').trans_eq (by ring))

end
end KPZ.Profiles
