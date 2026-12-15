module

public import KPZ.Reference.Rows
public import KPZ.Response.GaussianWalk

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Response (walk)

variable {x y F G E : Row} {a : Rate} {c d : ℝ} {i j : ℤ}

def profile (x : Row) (c : ℝ) : Row := fun i => walk i x + c

def forward (F E : Row) : Row := fun i => max (F (i-1)) (F i) + E i

def reverse (G E : Row) : Row := fun i => min (G i) (G (i+1)) - E (i+1)

def gradient (F : Row) : Row := fun i => F i - F (i-1)

@[simp] theorem profile_zero (x : Row) (c : ℝ) : profile x c 0 = c := by simp [profile]

@[fun_prop] theorem measurable_profile {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Row}
    {B : Ω → ℝ} (hx : Measurable X) (hb : Measurable B) :
    Measurable (fun w => profile (X w) (B w)) :=
  Measurable.of_eval fun i => ((Response.measurable_walk i).comp hx).add hb

@[fun_prop] theorem measurable_forward {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Row}
    (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => forward (X w) (Y w)) := by unfold forward; fun_prop

@[fun_prop] theorem measurable_reverse {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Row}
    (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => reverse (X w) (Y w)) := by unfold reverse; fun_prop

@[fun_prop] theorem measurable_gradient : Measurable gradient := by unfold gradient; fun_prop

@[simp] theorem gradient_profile (x : Row) (c : ℝ) : gradient (profile x c) = x := by
  funext i
  have he : Finset.Ioc (i-1) i = {i} := by
    ext k
    rw [Finset.mem_Ioc,Finset.mem_singleton]
    omega
  unfold gradient profile
  rw [add_sub_add_right_eq_sub,Response.walk_sub (by omega),he,
    Finset.sum_singleton]

@[simp] theorem profile_gradient (F : Row) : profile (gradient F) (F 0) = F := by
  let G := profile (gradient F) (F 0)
  have h (i : ℤ) : G i - G (i-1) = F i - F (i-1) :=
    congrFun (gradient_profile (gradient F) (F 0)) i
  funext i
  change G i = F i
  induction i using Int.induction_on with
  | zero => exact profile_zero _ _
  | succ k ih =>
    have he := h ((k:ℤ)+1)
    rw [add_sub_cancel_right] at he
    linarith
  | pred k ih =>
    have he := h (-(k:ℤ))
    linarith

theorem left_gain (F E : Row) (i : ℤ) :
    (applyRows split (gradient F,E)).1 i = forward F E i - F (i-1) := by
  change E i + max (F i-F (i-1)) 0 = max (F (i-1)) (F i) + E i - F (i-1)
  grind

theorem right_gain (F E : Row) (i : ℤ) :
    (applyRows split (gradient F,E)).2 i = forward F E i - F i := by
  change E i + max (-(F i-F (i-1))) 0 = max (F (i-1)) (F i) + E i - F i
  grind

theorem step (F E : Row) : (swapLayer (gradient F,E)).1 = gradient (forward F E) := by
  funext i
  change (applyRows split (gradient F,E)).1 i - (applyRows split (gradient F,E)).2 (i-1) =
    forward F E i - forward F E (i-1)
  rw [left_gain,right_gain]
  ring

theorem undo (F E : Row) : reverse (forward F E) (swapLayer (gradient F,E)).2 = F := by
  funext i
  change min (forward F E i) (forward F E (i+1)) -
    min ((applyRows split (gradient F,E)).1 (i+1)) ((applyRows split (gradient F,E)).2 (i+1-1)) =
    F i
  rw [left_gain,add_sub_cancel_right,right_gain]
  grind

theorem shift_zero (x E : Row) (c : ℝ) :
    forward (profile x c) E 0 = c + forward (profile x 0) E 0 := by
  simp [forward,profile]
  grind

theorem height_pair (x E : Row) (c : ℝ) :
    let G := profile (swapLayer (x,E)).1 (c + forward (profile x 0) E 0)
    G = forward (profile x c) E ∧ reverse G (swapLayer (x,E)).2 = profile x c := by
  have hs := step (profile x c) E
  have hu := undo (profile x c) E
  rw [gradient_profile] at hs hu
  dsimp only
  rw [hs,← shift_zero,profile_gradient]
  exact ⟨rfl,hu⟩

end
end KPZ.Reference
