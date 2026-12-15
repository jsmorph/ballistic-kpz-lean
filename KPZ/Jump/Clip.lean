module

public import KPZ.Jump.Density

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def clip : ℝ → ℝ := clamp (-1) 1

@[fun_prop] theorem continuous_clip : Continuous clip := by unfold clip clamp;fun_prop

theorem clip_bound (x : ℝ) : |clip x| ≤ 1 := abs_le.mpr (clamp_mem (by norm_num) _)

theorem clip_eq (h : |x| ≤ 1) : clip x = x := by
  rw [clip,clamp,max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]

theorem clip_lipschitz (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  have h : LipschitzWith 1 clip := (LipschitzWith.id.max_const (-1)).min_const 1
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul x y

def atom (p q x : ℝ) := exp ((p-q)/2 * clip x)

@[fun_prop] theorem continuous_atom (p q : ℝ) : Continuous (atom p q) := by unfold atom;fun_prop

theorem atom_bound (hp : |p| ≤ 1) (hq : |q| ≤ 1) (x : ℝ) :
    atom p q x ∈ Icc (exp (-1)) (exp 1) := by
  have hd : |(p-q)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_sub p q,hp,hq]
  have hx : |(p-q)/2 * clip x| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hd (clip_bound x) (abs_nonneg _) zero_le_one
  exact ⟨exp_le_exp.mpr (abs_le.mp hx).1,exp_le_exp.mpr (abs_le.mp hx).2⟩

theorem atom_test (hp : |p| ≤ 1) (hq : |q| ≤ 1) : Test (exp 1) (atom p q) :=
  ⟨(continuous_atom _ _).measurable,fun x => by
    rw [atom,abs_of_pos (exp_pos _)]; exact (atom_bound hp hq x).2⟩

@[simp] theorem atom_self (p x : ℝ) : atom p p x = 1 := by simp [atom]

def triple (τ : Time) (a b c p q : ℝ) (w : Pair) :=
  atom 0 p (gain τ 0 a w) * atom p q (gain τ 0 b w) * atom q 0 (gain τ 0 c w)

theorem triple_test (τ : Time) (a b c : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    Test (exp 3) (triple τ a b c p q) := by
  have h₁ := (atom_test (by norm_num : |(0:ℝ)| ≤ 1) hp).comp (measurable_gain τ 0 a)
  have h₂ := (atom_test hp hq).comp (measurable_gain τ 0 b)
  have h₃ := (atom_test hq (by norm_num : |(0:ℝ)| ≤ 1)).comp (measurable_gain τ 0 c)
  refine ⟨(h₁.measurable.mul h₂.measurable).mul h₃.measurable,fun w => ?_⟩
  rw [triple,abs_mul,abs_mul]
  have ht := mul_le_mul (mul_le_mul (h₁.bound w) (h₂.bound w) (abs_nonneg _) (exp_pos _).le)
    (h₃.bound w) (abs_nonneg _) (by positivity)
  rw [← exp_add,← exp_add,show (1:ℝ)+1+1=3 by norm_num] at ht
  exact ht

def Unclipped (τ : Time) (a b c : ℝ) (w : Pair) : Prop :=
  |gain τ 0 a w| ≤ 1 ∧ |gain τ 0 b w| ≤ 1 ∧ |gain τ 0 c w| ≤ 1

theorem exact_change (h : Unclipped τ a b c w) (p q : ℝ) :
    exp (energy a b c p q w.1) * triple τ a b c p q w = exp (energy a b c p q (Profiles.update τ w)) := by
  rw [energy_change,triple]
  simp only [atom,clip_eq h.1,clip_eq h.2.1,clip_eq h.2.2,zero_sub,sub_zero,exp_add]

end
end KPZ.Jump
