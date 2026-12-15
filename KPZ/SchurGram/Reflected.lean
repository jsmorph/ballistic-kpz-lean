module

public import KPZ.SchurGram.Andreief
public import KPZ.Laguerre.Polynomial

@[expose] public section

namespace KPZ.Schur

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set Matrix Triangle
variable {n m : ℕ} {u : ℝ} {f : Fin n → ℝ → ℝ} {x : Row n}
open Laguerre

theorem phi_mul (i j : ℕ) (x : ℝ) :
    phi i x * phi j x = ((-1:ℝ)^i * (-1:ℝ)^j) *
      (laguerrePhi 0 i x * laguerrePhi 0 j x) := by
  unfold phi
  ring

theorem integrable_phi_mul (i j : ℕ) :
    IntegrableOn (fun x => phi i x * phi j x) (Ioi 0) := by
  simp_rw [phi_mul]
  exact (integrableOn_laguerrePhi_mul_Ioi 0 i j).const_mul _

theorem phi_orthogonal (i j : ℕ) :
    (∫ x in Ioi 0, phi i x * phi j x) = if i = j then 1 else 0 := by
  simp_rw [phi_mul]
  rw [integral_const_mul,integral_laguerrePhi_mul_Ioi]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,mul_one,← mul_pow]
    simp
  simp [h]

theorem truncated_inner (hu : 0 ≤ u) (i j : ℕ) :
    (∫ x in Icc 0 (2*u), phi i x * phi j x) =
      (if i = j then 1 else 0) - tail u i j := by
  rw [eq_sub_iff_add_eq,← phi_orthogonal,integral_Icc_eq_integral_Ioc]
  have hs : 0 ≤ 2*u := by positivity
  have hi := integrable_phi_mul i j
  have hd : Disjoint (Ioc (0:ℝ) (2*u)) (Ioi (2*u)) :=
    disjoint_left.mpr fun _ h h' => h'.not_ge h.2
  rw [tail,← setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hs)),Ioc_union_Ioi_eq_Ioi hs]

theorem fold_integral (hu : 0 ≤ u) {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ x in Icc 0 u, h x + h (2*u-x)) = ∫ x in Icc 0 (2*u), h x := by
  have h₁ : Continuous (fun x => h (2*u-x)) := by fun_prop
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := u) h (2*u)
  rw [show 2*u-u = u by ring,sub_zero] at he
  rw [integral_add hh.integrableOn_Icc h₁.integrableOn_Icc,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu,
    ← intervalIntegral.integral_of_le hu,
    ← intervalIntegral.integral_of_le (mul_nonneg (by norm_num) hu),he]
  exact intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _)

theorem reflected_inner (hu : 0 ≤ u) (i j : ℕ) :
    (∫ x in Icc 0 u, reflected u i x * reflected u j x) =
      (if i = j then 1 else 0) - tail u i j -
        ∫ x in Icc 0 (2*u), phi i x * phi j (2*u-x) := by
  let a (x : ℝ) := phi i x * phi j x
  let b (x : ℝ) := phi i x * phi j (2*u-x)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have he (x : ℝ) : reflected u i x * reflected u j x =
      (a x-b x) + (a (2*u-x)-b (2*u-x)) := by
    unfold reflected a b
    rw [sub_sub_cancel]
    ring
  simp_rw [he]
  rw [fold_integral hu (h := fun x => a x - b x) (ha.sub hb),integral_sub ha.integrableOn_Icc hb.integrableOn_Icc]
  exact congrArg (· - ∫ x in Icc 0 (2*u), b x) (truncated_inner hu i j)

end
end KPZ.Schur
