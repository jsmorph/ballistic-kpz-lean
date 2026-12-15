module

public import KPZ.Profiles.Sequence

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

def maximum (R : ℝ) (f : Line) : ℝ := ‖f.restrict (Icc (-R) R)‖

@[fun_prop]
theorem continuous_maximum (R : ℝ) : Continuous (maximum R) :=
  (ContinuousMap.continuous_restrict _).norm

theorem maximum_nonneg (R : ℝ) (f : Line) : 0 ≤ maximum R f := norm_nonneg _

theorem le_maximum (f : Line) (hu : |u| ≤ R) : |f u| ≤ maximum R f := by
  rw [← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm (f.restrict (Icc (-R) R)) ⟨u,abs_le.mp hu⟩

theorem maximum_le {f : Line} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, |u| ≤ R → |f u| ≤ C) : maximum R f ≤ C := by
  apply (ContinuousMap.norm_le _ hC).mpr
  intro x
  rw [Real.norm_eq_abs]
  exact h _ (abs_le.mpr x.property)

theorem max_le_excursion (hn : 0 < n) (hR : 0 ≤ R)
    (h : 1 + spatialWidth n * R ≤ D*spatialWidth s) (w : Profile) :
    maximum R (scaled n w) ≤
      (beta n)⁻¹ * excursion (window 0 ⌊D*spatialWidth s⌋₊) w := by
  have hw := spatialWidth_pos (Nat.cast_pos.mpr hn)
  have hβ := beta_pos n
  apply maximum_le (mul_nonneg (inv_nonneg.mpr hβ.le) (excursion_nonneg _ _))
  intro u hu
  apply Intrinsic.line_bound (f := fun i => coord n i w) (x := spatialWidth n * u)
  intro i hi
  have hi' : i ∈ window 0 ⌊D*spatialWidth s⌋₊ :=
    (window_iff ((by positivity : 0 ≤ 1 + spatialWidth n * R).trans h)).mpr
      ((Intrinsic.corner_size hw hi hu).trans h)
  change |(beta n)⁻¹ * value i w| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hβ)]
  exact mul_le_mul_of_nonneg_left (pin_le_excursion hi' w) (inv_nonneg.mpr hβ.le)

theorem max_bounds (hρ : StationarySlopes ρ) (hD : 1 ≤ D)
    (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ s : ℝ≥0, 1 ≤ s → ∀ R : ℝ, 0 ≤ R →
      1 + spatialWidth n*R ≤ D*spatialWidth s →
      NormBound (ρ : Measure Profile) (fun w => maximum R (scaled n w)) p₀
        (C*(beta s / beta n)) := by
  obtain ⟨C,hC,h⟩ := window_moments hρ angular_contraction Centered.tail beta_growth
    superlinear_loss hD hp hp'
  refine ⟨C,hC,fun n hn s hs R hR hh => ?_⟩
  have hu := (h s hs).const_mul (inv_nonneg.mpr (beta_pos n).le)
  rw [show C*(beta s / beta n) = (beta n)⁻¹*(C*beta s) by ring]
  apply hu.mono_ae ((continuous_maximum _).measurable.comp (measurable_scaled _)).aestronglyMeasurable
  filter_upwards with w
  rw [Function.comp_apply,abs_of_nonneg (maximum_nonneg _ _)]
  exact (max_le_excursion hn hR hh w).trans (le_abs_self _)

theorem norm_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} {Y : X → ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (hm : Continuous Y)
    (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, eLpNorm Y p₀ (μ n : Measure X) ≤ ENNReal.ofReal C) :
    NormBound (ν : Measure X) Y p₀ C := by
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have hp₁ := ENNReal.toReal_pos hp₀ hp'
  have he : eLpNorm Y p₀ (ν : Measure X) ≤ ENNReal.ofReal C := by
    have hb (ρ : ProbabilityMeasure X) :
        eLpNorm Y p₀ (ρ : Measure X) ^ p₀.toReal =
        ∫⁻ x, ENNReal.ofReal (|Y x| ^ p₀.toReal) ∂(ρ : Measure X) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp'
        hm.aestronglyMeasurable,one_div,ENNReal.rpow_inv_rpow hp₁.ne']
      simp only [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₁.le]
    apply (ENNReal.rpow_le_rpow_iff hp₁).mp
    rw [hb]
    have hc : Continuous (fun x => |Y x| ^ p₀.toReal) :=
      (continuous_rpow_const hp₁.le).comp hm.abs
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hc
      (fun x => by positivity)
      (fun _ hg => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hg)).trans ?_
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [h] with n hn
    rw [← hb]
    exact ENNReal.rpow_le_rpow hn hp₁.le
  have ht := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨memLp_iff.mpr ht,?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.le_ofReal_iff_toReal_le ht.ne hC).mp he

theorem upper (hρ : StationarySlopes ρ) (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw},
      Converges ρ κ A₀ W₀ σ ν → ∀ τ : Time,
      NormBound (σ : Measure Line) (maximum (W₀ τ)) p₀ (C*A₀ τ) := by
  obtain ⟨C,hC,h⟩ := max_bounds hρ (by norm_num : (1:ℝ) ≤ 4) hp hp'
  refine ⟨2*C,by positivity,fun {κ A₀ W₀ σ ν} hl τ => ?_⟩
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  apply norm_limit hl.profile (continuous_maximum _) hp hp' (by positivity)
  filter_upwards [hl.positive,(hl.stretch_large τ).eventually_ge_atTop 1,
    (hl.stretch_width_large τ).eventually_ge_atTop 1,
    (hl.height_ratio τ).eventually (gt_mem_nhds (show A₀ τ < 2*A₀ τ by linarith)),
    (hl.width_ratio τ).eventually (lt_mem_nhds (show W₀ τ/2 < W₀ τ by linarith))]
    with j hn hs hs' ha' hw'
  have hw₀ := spatialWidth_pos (Nat.cast_pos.mpr hn)
  have hw'' := (lt_div_iff₀ hw₀).mp hw'
  have hu := h _ hn _ hs (W₀ τ) hw.le (by linarith)
  rw [lineLaw_eq,eLpNorm_map_measure (continuous_maximum _).measurable.aestronglyMeasurable
    (measurable_scaled _).aemeasurable]
  refine (ENNReal.le_ofReal_iff_toReal_le hu.finite.eLpNorm_ne_top (by positivity)).mpr ?_
  rw [toReal_eLpNorm]
  exact hu.bound.trans ((mul_le_mul_of_nonneg_left (le_of_lt ha') hC.le).trans_eq (by ring))

end
end KPZ.Profiles
