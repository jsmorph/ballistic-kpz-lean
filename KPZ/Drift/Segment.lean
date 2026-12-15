module

public import KPZ.Drift.Linear
public import KPZ.Brownian.Basic

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}

def segment (a b p : ℝ) : Line :=
  ⟨fun x => p*(min (max x a) b - min (max (0:ℝ) a) b),by fun_prop⟩

theorem segment_apply (a b p x : ℝ) :
    segment a b p x = p*(min (max x a) b - min (max (0:ℝ) a) b) := rfl

@[simp] theorem segment_zero (a b p : ℝ) : segment a b p 0 = 0 := by simp [segment_apply]

theorem segment_lipschitz (a b : ℝ) (hp : |p| ≤ A) : LipschitzWith A (segment a b p) := by
  have hh : LipschitzWith 1 (fun x : ℝ => min (max x a) b) :=
    (LipschitzWith.id.max_const a).min_const b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he := hh.dist_le_mul x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at he
  rw [Real.dist_eq,Real.dist_eq,segment_apply,segment_apply,← mul_sub,sub_sub_sub_cancel_right,abs_mul]
  exact mul_le_mul hp he (abs_nonneg _) A.coe_nonneg

theorem segment_inside (ha : a ≤ 0) (hb : 0 ≤ b) (hx : a ≤ x) (hx' : x ≤ b) (p : ℝ) :
    segment a b p x = p*x := by
  rw [segment_apply,max_eq_left hx,min_eq_left hx',max_eq_left ha,min_eq_left hb,sub_zero]

theorem segment_left (hab : a ≤ b) (hx : x ≤ a) (p : ℝ) :
    segment a b p x = segment a b p a := by
  simp only [segment_apply,max_eq_right hx,max_self,min_eq_left hab]

theorem segment_right (hab : a ≤ b) (hx : b ≤ x) (p : ℝ) :
    segment a b p x = segment a b p b := by
  simp only [segment_apply,max_eq_left (hab.trans hx),max_eq_left hab,min_eq_right hx,min_self]

theorem segment_change (hab : a ≤ b) (p : ℝ) :
    segment a b p b - segment a b p a = p*(b-a) := by
  rw [segment_apply,segment_apply,max_eq_left hab,min_self,max_self,min_eq_left hab,← mul_sub,
    sub_sub_sub_cancel_right]

theorem segment_add (a b p q : ℝ) :
    segment a b (p+q) = segment a b p + segment a b q := by
  ext
  simp only [segment_apply,ContinuousMap.add_apply,add_mul]

private theorem min_max_abs (hab : a ≤ b) (x : ℝ) :
    min (max x a) b = (a+b+|x-a|-|x-b|)/2 := by
  rcases le_total x a with h|h
  · rw [max_eq_right h,min_eq_left hab,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (h.trans hab))]
    ring
  rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total x b with h'|h'
  · rw [min_eq_left h',abs_of_nonpos (sub_nonpos.mpr h')]
    ring
  rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
  ring

theorem segment_abs (hab : a ≤ b) (p x : ℝ) :
    segment a b p x = p*((|x-a|-|x-b|+|b|-|a|)/2) := by
  rw [segment_apply,min_max_abs hab,min_max_abs hab,zero_sub,zero_sub,abs_neg,abs_neg]
  ring

def gap (a b : ℝ) (f : Line) := f b - f a

@[fun_prop] theorem continuous_gap (a b : ℝ) : Continuous (gap a b) :=
  (continuous_eval_const _).sub (continuous_eval_const _)

theorem gap_shift (hab : a ≤ b) (p : ℝ) (f : Line) :
    gap a b (f + segment a b p) = gap a b f + p*(b-a) := by
  rw [gap,gap,ContinuousMap.add_apply,ContinuousMap.add_apply,add_sub_add_comm,segment_change hab]

def density (V : ℝ≥0) (a b p : ℝ) (f : Line) :=
  exp (p/V * gap a b f - p^2*(b-a)/(2*V))

@[fun_prop] theorem continuous_density (V : ℝ≥0) (a b p : ℝ) :
    Continuous (density V a b p) := by unfold density; fun_prop

theorem density_pos (V : ℝ≥0) (a b p : ℝ) (f : Line) :
    0 < density V a b p f := exp_pos _

end
end KPZ.Drift
