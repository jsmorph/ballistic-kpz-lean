module

public import KPZ.Profiles.Moving
public import KPZ.Profiles.Supremum
public import KPZ.Profiles.Lower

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

variable {z : ℕ → ℝ}

theorem moving_bound (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hz : Tendsto z atTop (𝓝 u)) (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      NormBound (ρ : Measure Profile) (fun w => scaled (κ j) w (z j)) p₀ C := by
  obtain ⟨C,hC,h⟩ := max_bounds hρ (show 1 ≤ |u|+2 by linarith [abs_nonneg u]) hp hp'
  refine ⟨C,hC,?_⟩
  filter_upwards [hl.positive,hl.width_large.eventually_ge_atTop 1,
    hz.abs.eventually (gt_mem_nhds (show |u| < |u|+1 by linarith))] with j hj hw hz'
  have hu := h (κ j) hj (κ j) (by exact_mod_cast hj) (|u|+1) (by positivity) (by linarith)
  rw [div_self (beta_pos _).ne',mul_one] at hu
  apply hu.mono_ae ((ContinuousMap.measurable_eval _).comp
    (measurable_scaled _)).aestronglyMeasurable
  filter_upwards with w
  exact (le_maximum _ (le_of_lt hz')).trans (le_abs_self _)

theorem value_centered (hρ : StationarySlopes ρ) (n : ℕ) (u : ℝ) :
    (∫ w, scaled n w u ∂(ρ : Measure Profile)) = 0 := by
  have hm (i : ℤ) : Integrable (coord n i) (ρ : Measure Profile) :=
    (integrable_value hρ i).const_mul _
  have hz (a : ℝ) (i : ℤ) :
      (∫ w, a * coord n i w ∂(ρ : Measure Profile)) = 0 := by
    simp only [coord,Pi.smul_apply,smul_eq_mul,value,integral_const_mul,
      (centered_pin hρ.integrable hρ.centered _).2,mul_zero]
  change (∫ w, line _ (coord n) w ∂(ρ : Measure Profile)) = 0
  simp only [line,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [integral_add ((hm _).const_mul _) ((hm _).const_mul _),hz,hz,add_zero]

theorem centered (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (u : ℝ) :
    Integrable (fun f : Line => f u) (σ : Measure Line) ∧
    (∫ f, f u ∂(σ : Measure Line)) = 0 := by
  have he := hl.evaluate (tendsto_const_nhds (x := u))
  obtain ⟨C,_,h⟩ := moving_bound hρ hl (tendsto_const_nhds (x := u))
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num)
  have hb := h.mono fun _ hj => hj.square_integral
  have hi := (weak_second_moment he hb).1
  refine ⟨((memLp_two_iff_integrable_sq
    he.aemeasurable_limit.aestronglyMeasurable).mpr hi).integrable (by norm_num),?_⟩
  exact tendsto_nhds_unique (weak_mean he hb)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (value_centered hρ _ _).symm))

theorem mean_abs (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hz : Tendsto z atTop (𝓝 u)) :
    Tendsto (fun j => ∫ w, |scaled (κ j) w (z j)| ∂(ρ : Measure Profile)) atTop
      (𝓝 (∫ f, |f u| ∂(σ : Measure Line))) := by
  obtain ⟨C,_,h⟩ := moving_bound hρ hl hz (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num)
  exact weak_mean ((hl.evaluate hz).continuous_comp continuous_abs)
    (h.mono fun _ hj => hj.abs.square_integral)

theorem mean_grid (ρ : ProbabilityMeasure Profile) (hn : 0 < n) (m : ℕ) :
    (∫ w, |scaled n w ((m:ℝ)/spatialWidth n)| ∂(ρ : Measure Profile)) = c ρ m / beta n := by
  simp_rw [← Int.cast_natCast (R := ℝ) m,scaled_grid hn,abs_div,abs_of_pos (beta_pos _)]
  exact integral_div _ _

theorem lower_limit (hρ : StationarySlopes ρ) (hu : BetaUpperGrowth) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {κ : ℕ → ℕ} {A₀ W₀ : Curve} {σ : LineLaw} {ν : FieldLaw},
      Converges ρ κ A₀ W₀ σ ν → ∀ τ : Time,
      c₀*A₀ τ ≤ ∫ f, |f (W₀ τ)| ∂(σ : Measure Line) := by
  obtain ⟨b,hb,h⟩ := lower hρ hu
  refine ⟨b,hb,fun {κ A₀ W₀ σ ν} hl τ => ?_⟩
  have hW := hl.stretch_width_large τ
  have h₁ := (hl.height_ratio τ).const_mul b
  have h₂ := mean_abs hρ hl (floor_ratio (hW.eventually_ge_atTop 0)
    hl.width_large (hl.width_ratio τ))
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [hl.positive,hW.eventually_ge_atTop 2,(hl.stretch_large τ).eventually_ge_atTop 1]
    with j hn hw ht
  let t := stretch (κ j) τ
  have hw' : 2 ≤ spatialWidth t := hw
  let m := ⌊spatialWidth t⌋₊
  have hf : spatialWidth t < m+1 := Nat.lt_floor_add_one _
  have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
  have hg := h t ht m hm (by linarith)
    ((Nat.floor_le (by linarith : 0 ≤ spatialWidth t)).trans (by linarith))
  rw [mean_grid ρ hn,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hg (beta_pos _).le

end
end KPZ.Profiles
