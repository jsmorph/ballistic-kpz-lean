module

public import KPZ.JointLaw.Brownian.Shift

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

namespace Right

variable {R : ℝ}

def scale (a R : ℝ) (j : ℕ) := a*R^j

def clock (a R : ℝ) (j : ℕ) := scale a R j ^ 2 - a^2

def increment (a R z : ℝ) (j : ℕ) (f : Line) : ℝ :=
  (√(clock a R (j+1)-clock a R j))⁻¹ *
    Drift.gap (z + clock a R j) (z + clock a R (j+1)) f

def size (a R z : ℝ) (j : ℕ) (f : Line) :=
  |Drift.gap z (z + clock a R j) f| / scale a R j

def cost (a R z : ℝ) (n : ℕ) (f : Line) : ℝ :=
  ∑ i : Fin n, |increment a R z i.val f|

@[fun_prop] theorem measurable_increment (a R z : ℝ) (j : ℕ) :
    Measurable (increment a R z j) := by unfold increment;fun_prop

@[fun_prop] theorem measurable_cost (a R z : ℝ) (n : ℕ) :
    Measurable (cost a R z n) := by unfold cost;fun_prop

theorem scale_succ (a R : ℝ) (j : ℕ) : scale a R (j+1) = scale a R j * R := by
  simp [scale,pow_succ,mul_assoc]

theorem scale_ge (ha : 0 < a) (hR : 2 ≤ R) (j : ℕ) : a ≤ scale a R j :=
  le_mul_of_one_le_right ha.le (one_le_pow₀ (by linarith : 1 ≤ R))

theorem scale_pos (ha : 0 < a) (hR : 2 ≤ R) (j : ℕ) : 0 < scale a R j :=
  ha.trans_le (scale_ge ha hR j)

theorem scale_double (ha : 0 < a) (hR : 2 ≤ R) (j : ℕ) :
    2 * scale a R j ≤ scale a R (j+1) := by
  rw [scale_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hR (scale_pos ha hR j).le

theorem scale_strict (ha : 0 < a) (hR : 2 ≤ R) : StrictMono (scale a R) :=
  strictMono_nat_of_lt_succ fun i =>
    (by linarith [scale_double ha hR i,scale_pos ha hR i])

theorem clock_strict (ha : 0 < a) (hR : 2 ≤ R) : StrictMono (clock a R) := by
  intro i j hij
  exact sub_lt_sub_right (pow_lt_pow_left₀ (scale_strict ha hR hij)
    (scale_pos ha hR i).le (by norm_num : 2 ≠ 0)) _

theorem clock_nonneg (ha : 0 < a) (hR : 2 ≤ R) (i : ℕ) : 0 ≤ clock a R i := by
  unfold clock
  exact sub_nonneg.mpr (pow_le_pow_left₀ ha.le (scale_ge ha hR _) _)

theorem clock_width (ha : 0 < a) (hR : 2 ≤ R) (j : ℕ) :
    scale a R (j+1)/2 ≤ √(clock a R (j+1)-clock a R j) ∧
      √(clock a R (j+1)-clock a R j) ≤ scale a R (j+1) := by
  have he := scale_pos ha hR (j+1)
  have hl := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (scale_pos ha hR j).le) (scale_double ha hR j) 2
  unfold clock
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (scale a R j)])
  exact (Real.sqrt_le_iff.mpr ⟨he.le,by linarith [sq_nonneg (scale a R j)]⟩)

theorem increment_law (h : Brownian.Law σ 2) (ha : 0 < a) (hR : 2 ≤ R) (z : ℝ)
    (j : ℕ) : MeasurePreserving (increment a R z j) (σ : Measure Line) (gaussianReal 0 2) := by
  have ht := clock_strict ha hR (Nat.lt_succ_self j)
  have h₁ := gap_length h (add_le_add_right ht.le z)
  rw [add_sub_add_left_eq_sub] at h₁
  let l := clock a R (j+1)-clock a R j
  have hl : 0 < l := sub_pos.mpr ht
  have hm : MeasurePreserving (fun x : ℝ => (√l)⁻¹*x) (normal l) (gaussianReal 0 2) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_ofNat,coe_toNNReal _ hl.le,
      inv_pow,sq_sqrt hl.le]
    field_simp
  exact hm.comp h₁

theorem increments_indep (h : Brownian.Law σ 2) (ha : 0 < a) (hR : 2 ≤ R)
    (z : ℝ) (n : ℕ) :
    iIndepFun (fun i : Fin n => increment a R z i.val) (σ : Measure Line) := by
  let x (i : ℕ) := z + clock a R i
  have hm : Monotone x := fun _ _ hij => add_le_add_right ((clock_strict ha hR).monotone hij) z
  have hi := Jump.independent h (a := fun i : Fin n => x i.val) (b := fun i => x (i.val+1))
    (fun i => hm (Nat.le_succ i.val)) (by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h₁|h₁
      · exact Or.inl (hm h₁)
      exact Or.inr (hm h₁))
  let f (i : Fin n) (p : Line) :=
    (√(clock a R (i.val+1)-clock a R i.val))⁻¹ * p (x (i.val+1))
  have he : (fun i : Fin n => increment a R z i.val) =
      fun i => f i ∘ Jump.pin (x i.val) (x (i.val+1)) := by
    funext i p
    dsimp only [Function.comp_apply,f]
    rw [Jump.pin_inside (right_mem_Icc.mpr (hm (Nat.le_succ i.val)))]
    rfl
  rw [he]
  exact hi.comp _ (fun i => measurable_const.mul (continuous_eval_const _).measurable)

end Right

end
end KPZ.JointLaw.Branch
