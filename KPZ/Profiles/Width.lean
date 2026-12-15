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

variable (hl : Converges ρ κ A₀ W₀ σ ν)
include hl

theorem Converges.width_unit : W₀ unitTime = 1 := (width.limits hl.large hl.space).1

theorem Converges.height_unit : A₀ unitTime = 1 := (amplitude.limits hl.large hl.height).1

theorem Converges.width_mono : Monotone W₀ := (width.limits hl.large hl.space).2.2.1

theorem Converges.height_mono : Monotone A₀ := (amplitude.limits hl.large hl.height).2.2.1

theorem Converges.compare (x y : Time) (h : x ≤ y) :
    A₀ y / A₀ x ≤ W₀ y / W₀ x := by
  rw [div_le_div_iff₀ (hl.height_pos _) (hl.width_pos _)]
  apply le_of_tendsto_of_tendsto ((hl.height_ratio y).mul (hl.width_ratio x))
    ((hl.width_ratio y).mul (hl.height_ratio x))
  filter_upwards [hl.positive] with j hn
  have hx := stretch_pos hn x
  have hy := stretch_pos hn y
  have h₁ := (div_le_div_iff₀ (spatialWidth_pos hy) (beta_pos _)).mp
    (spatialWidth_ratio hx (stretch_le (κ j) h)).2
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm (spatialWidth (κ j)),mul_comm
    (beta (stretch (κ j) y)),mul_comm (spatialWidth (stretch (κ j) y))]
  exact div_le_div_of_nonneg_right h₁ (mul_nonneg (beta_pos _).le
    (spatialWidth_pos (Nat.cast_pos.mpr hn)).le)

theorem Converges.growth :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ x y : Time, x ≤ y →
      c*(y.val/x.val)^η ≤ A₀ y/A₀ x := by
  obtain ⟨c,η,hc,hη,h⟩ := beta_growth
  refine ⟨c,η,hc,hη,fun x y hxy => ?_⟩
  apply ge_of_tendsto ((hl.height_ratio y).div (hl.height_ratio x) (hl.height_pos x).ne')
  filter_upwards [hl.positive,(hl.stretch_large x).eventually_ge_atTop 1] with j hn hx
  have he := h _ _ hx (stretch_le (κ j) hxy)
  rw [stretch_val,stretch_val,mul_div_mul_left _ _ (Nat.cast_pos.mpr hn).ne'] at he
  rw [Pi.div_apply,div_div_div_cancel_right₀ (beta_pos (κ j)).ne']
  exact he

theorem Converges.width_surj (hu : 0 < u) : ∃ τ : Time, W₀ τ = u := by
  obtain ⟨c,η,hc,hη,h⟩ := hl.growth
  obtain ⟨R,hR,h₁,h₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (((tendsto_rpow_atTop hη).eventually_ge_atTop (u/c)).and
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (u⁻¹/c)))).exists
  have hR' := zero_lt_one.trans_le hR
  let l : Time := ⟨R⁻¹,inv_pos.mpr hR'⟩
  let r : Time := ⟨R,hR'⟩
  have hl' : l ≤ unitTime := inv_le_one_of_one_le₀ hR
  have hr' : unitTime ≤ r := hR
  have hh := (h unitTime r hr').trans (hl.compare _ _ hr')
  have hh' := (h l unitTime hl').trans (hl.compare _ _ hl')
  rw [hl.width_unit,div_one,show unitTime.val = 1 from rfl,div_one] at hh
  rw [hl.width_unit,one_div,show unitTime.val = 1 from rfl,one_div,
    show l.val = _ from rfl,inv_inv] at hh'
  have hv := ((div_le_iff₀' hc).mp h₂).trans hh'
  let : PreconnectedSpace Time := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  exact intermediate_value_univ l r W₀.continuous
    ⟨(inv_le_inv₀ hu (hl.width_pos l)).mp hv,((div_le_iff₀' hc).mp h₁).trans hh⟩

end
end KPZ.Profiles
