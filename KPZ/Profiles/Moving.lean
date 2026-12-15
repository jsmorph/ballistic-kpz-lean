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

theorem moving {P S Y Ω : Type*} [TopologicalSpace P]
    [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S] [PolishSpace S]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S} {ν₀ : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (h : Tendsto ν₀ atTop (𝓝 ν)) (hX : ∀ j, MeasurePreserving (X j) μ (ν₀ j))
    (f : C(P × S,Y)) {z : ℕ → P} {y : P} (hz : Tendsto z atTop (𝓝 y)) :
    TendstoInDistribution (fun j ω => f (z j,X j ω)) atTop (fun s => f (y,s))
      (fun _ => μ) (ν : Measure S) := by
  have hm (x : P) : Measurable (fun s => f (x,s)) :=
    (f.curry x).continuous.measurable
  have ht := tendsto_map_of_locallyUniformly_tendsto h (fun j => f.curry (z j)) (f.curry y)
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      ((f.curry.continuous.tendsto _).comp hz))
  refine ⟨fun j => ((hm _).comp (hX j).measurable).aemeasurable,(hm _).aemeasurable,?_⟩
  apply ht.congr
  intro j
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,← (hX j).map_eq,
    Measure.map_map (f.curry _).continuous.measurable (hX j).measurable]
  rfl

theorem scaled_law (ρ : ProbabilityMeasure Profile) (n : ℕ) :
    MeasurePreserving (scaled n) (ρ : Measure Profile) (lineLaw ρ n) :=
  ⟨measurable_scaled _,rfl⟩

abbrev Sample := Profile × Timeline

def sample (n : ℕ) : Sample → Pair :=
  Prod.map (scaled n) (Intrinsic.field n (spatialWidth n) (beta n))

theorem sample_law (ρ : ProbabilityMeasure Profile) (n : ℕ) :
    MeasurePreserving (sample n) (initial ρ) ((lineLaw ρ n).prod (env n)) :=
  (scaled_law _ _).prod (show MeasurePreserving (Intrinsic.field n (spatialWidth n) (beta n))
    process (env n) from ⟨Intrinsic.measurable_field _ _ _,rfl⟩)

theorem Converges.evaluate (hl : Converges ρ κ A₀ W₀ σ ν)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 u)) :
    TendstoInDistribution (fun j w => scaled (κ j) w (z j)) atTop (fun f : Line => f u)
      (fun _ => (ρ : Measure Profile)) (σ : Measure Line) :=
  moving hl.profile (fun _ => scaled_law _ _) (⟨fun p => p.2 p.1,
    continuous_snd.eval continuous_fst⟩ : C(ℝ × Line,ℝ)) hz

def position (n : ℕ) (x : ℝ) := ⌊spatialWidth n*x⌋

def point (n : ℕ) (x : ℝ) := (position n x : ℝ)/spatialWidth n

theorem Converges.point (hl : Converges ρ κ A₀ W₀ σ ν) (u : ℝ) :
    Tendsto (fun j => Profiles.point (κ j) u) atTop (𝓝 u) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hl.width_large
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [hl.positive] with j hj
  have hp := spatialWidth_pos (Nat.cast_pos.mpr hj)
  rw [Real.dist_eq,Profiles.point,div_sub' hp.ne',abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  exact Corner.close (.inl rfl)

theorem floor_ratio {U V : ℕ → ℝ} (hU : ∀ᶠ j in atTop, 0 ≤ U j)
    (hV : Tendsto V atTop atTop) (h : Tendsto (fun j => U j / V j) atTop (𝓝 u)) :
    Tendsto (fun j => (⌊U j⌋₊:ℝ)/V j) atTop (𝓝 u) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hV
  have h' := h.sub ht
  rw [sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h ?_ ?_
  · filter_upwards [hV.eventually_gt_atTop 0] with j hj
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (U j)]) hj.le
  · filter_upwards [hU,hV.eventually_gt_atTop 0] with j h₁ h₂
    exact div_le_div_of_nonneg_right (Nat.floor_le h₁) h₂.le

def steps (n : ℕ) (τ : Time) := ⌊(stretch n τ:ℝ)⌋₊

theorem Converges.steps_ratio (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    Tendsto (fun j => (steps (κ j) τ:ℝ)/κ j) atTop (𝓝 τ.val) := by
  apply floor_ratio (Eventually.of_forall fun _ => NNReal.coe_nonneg _)
    (tendsto_natCast_atTop_atTop.comp hl.large)
  apply tendsto_const_nhds.congr'
  filter_upwards [hl.positive] with j hj
  rw [stretch_val,Function.comp_apply,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hj).ne']

def stepTime (n : ℕ) (τ : Time) : Time :=
  if h : 0 < (steps n τ:ℝ)/n then ⟨_,h⟩ else unitTime

theorem Converges.steps_large (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    Tendsto (fun j => steps (κ j) τ) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [(hl.stretch_large τ).eventually_ge_atTop m] with j hj
  exact Nat.le_floor (by exact_mod_cast hj)

theorem stepTime_val (hn : 0 < n) (hs : 0 < steps n τ) :
    (stepTime n τ).val = (steps n τ:ℝ)/n := by simp [stepTime,div_pos
      (Nat.cast_pos.mpr hs : (0:ℝ) < _) (Nat.cast_pos.mpr hn)]

theorem Converges.stepTime_limit (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    Tendsto (fun j => stepTime (κ j) τ) atTop (𝓝 τ) := by
  rw [tendsto_subtype_rng]
  exact (hl.steps_ratio τ).congr' (((hl.positive).and
    ((hl.steps_large τ).eventually_gt_atTop 0)).mono fun _ h => (stepTime_val h.1 h.2).symm)

theorem Converges.rounded (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time)
    {X : ℝ≥0 → ℝ} (hX : Scale X) {g : Curve}
    (h : Tendsto (fun j => hX.curve (κ j)) atTop (𝓝 g)) :
    Tendsto (fun j => X (steps (κ j) τ) / X (κ j)) atTop (𝓝 (g τ)) := by
  apply (h.eval (hl.stepTime_limit τ)).congr'
  filter_upwards [hl.positive,(hl.steps_large τ).eventually_gt_atTop 0] with j hn hs
  have he : stretch (κ j) (stepTime (κ j) τ) = steps (κ j) τ := by
    apply NNReal.eq
    rw [stretch_val,stepTime_val hn hs,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',
      NNReal.coe_natCast]
  simp only [Scale.curve,ContinuousMap.coe_mk,he]

end
end KPZ.Profiles
