module

public import KPZ.Intervals.Future

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile} {a b c : ℝ}

def increase (a b : ℝ) (x : ℤ) (z : Trajectory) : ℝ :=
  rise x (state a z) (noise z (a,b))

/-- The signed, uncentered height change at the origin since time zero. -/
def level (t : ℝ) (z : Trajectory) : ℝ := increase 0 t 0 z - increase t 0 0 z

/-- The centered equilibrium height, normalized by H(0,0) = 0. -/
def H (t : ℝ) (x : ℤ) (z : Trajectory) : ℝ :=
  level t z + pin (state t z) x - speed*t

@[simp] theorem level_zero (z : Trajectory) : level 0 z = 0 := sub_self _
@[simp] theorem H_origin (z : Trajectory) : H 0 0 z = 0 := by simp [H]

@[fun_prop] theorem measurable_increase (a b : ℝ) (x : ℤ) : Measurable (increase a b x) := by
  unfold increase
  have hm : Measurable (fun z => (state a z,noise z (a,b))) :=
    (measurable_state a).prodMk ((measurable_pi_apply (a,b)).comp measurable_noise)
  simpa only [Function.comp_def] using (measurable_rise x).comp hm

@[fun_prop] theorem measurable_level (t : ℝ) : Measurable (level t) :=
  (measurable_increase 0 t 0).sub (measurable_increase t 0 0)

@[fun_prop] theorem measurable_spatial (t : ℝ) (x : ℤ) :
    Measurable (fun z => (pin (state t z) x : ℝ)) :=
  (continuous_coordinate x).measurable.comp (continuous_pin.measurable.comp (measurable_state t))

@[fun_prop] theorem measurable_H (t : ℝ) (x : ℤ) : Measurable (H t x) :=
  ((measurable_level t).add (measurable_spatial t x)).sub measurable_const

theorem increase_zero (hπ : StationarySlopes π) (h : b ≤ a) :
    ∀ᵐ z ∂joint hπ, ∀ x, increase a b x z = 0 := by
  filter_upwards [(noise_law hπ).quasiMeasurePreserving.ae (inactive h)] with z hz
  simp [increase,hz]

theorem level_sub (hπ : StationarySlopes π) (h : a ≤ b) :
    ∀ᵐ z ∂joint hπ, level b z - level a z = increase a b 0 z := by
  rcases le_total 0 a with ha|ha
  · filter_upwards [increase_zero hπ (ha.trans h),increase_zero hπ ha,
      rise_add hπ ha h] with z h1 h2 h3
    have he : increase 0 b 0 z = increase 0 a 0 z + increase a b 0 z := h3 _
    rw [level,level,h1,h2,he]
    ring
  rcases le_total b 0 with hb|hb
  · filter_upwards [increase_zero hπ hb,increase_zero hπ ha,
      rise_add hπ h hb] with z h1 h2 h3
    have he : increase a 0 0 z = increase a b 0 z + increase b 0 0 z := h3 _
    rw [level,level,h1,h2,he]
    ring
  · filter_upwards [increase_zero hπ hb,increase_zero hπ ha,
      rise_add hπ ha hb] with z h1 h2 h3
    have he : increase a b 0 z = increase a 0 0 z + increase 0 b 0 z := h3 _
    rw [level,level,h1,h2,he]
    ring

theorem H_spatial (t : ℝ) (x y : ℤ) (z : Trajectory) :
    H t y z - H t x z = (pin (state t z) y : ℝ) - pin (state t z) x := by
  unfold H
  ring

theorem H_from_origin (t : ℝ) (x : ℤ) (z : Trajectory) :
    H t x z - H t 0 z = pin (state t z) x := by
  simp [H_spatial]

theorem H_step (hπ : StationarySlopes π) (h : a ≤ b) :
    ∀ᵐ z ∂joint hπ, ∀ x y, H b y z - H a x z =
      (flow (pin (state a z)) (noise z (a,b)) y : ℝ) - pin (state a z) x - speed*(b-a) := by
  filter_upwards [level_sub hπ h,state_advance hπ h] with z hz he
  intro x y
  rw [H,H,he,advance,pin_gradient,show level b z = increase a b 0 z + level a z
    from sub_eq_iff_eq_add.mp hz]
  simp only [increase,rise,Int.cast_sub,pin_zero,Int.cast_zero]
  ring

theorem H_vertical (hπ : StationarySlopes π) (h : a ≤ b) :
    ∀ᵐ z ∂joint hπ, ∀ x, H b x z - H a x z = increase a b x z - speed*(b-a) := by
  filter_upwards [H_step hπ h] with z hz
  intro x
  rw [hz,increase,rise,Int.cast_sub]

theorem H_vertical_lower (hπ : StationarySlopes π) (h : a ≤ b) :
    ∀ᵐ z ∂joint hπ, ∀ x, -speed*(b-a) ≤ H b x z - H a x z := by
  filter_upwards [H_vertical hπ h,noise_regular hπ a b] with z hz hr
  intro x
  rw [hz,increase]
  linarith [rise_nonneg hr x (state a z)]

end
end KPZ.Intervals
