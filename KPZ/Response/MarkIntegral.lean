module

public import KPZ.Response.MarkLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

open scoped ENNReal

theorem moment (t : ℝ) (m n : ℕ) :
    (∫ x in (0:ℝ)..t, x^m * (t-x)^n) =
      t^(m+n+1) * m.factorial * n.factorial / (m+n+1).factorial := by
  induction n generalizing m with
  | zero =>
    simp [integral_pow, Nat.factorial_succ]
    field_simp
  | succ n ih =>
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ => (t-x)^(n+1)) (v := fun x : ℝ => x^(m+1))
      (u' := fun x => -((n:ℝ)+1)*(t-x)^n)
      (v' := fun x => ((m:ℝ)+1)*x^m) (a := 0) (b := t)
      (fun x _ => by
        convert ((hasDerivAt_id' x).const_sub t).pow (n+1) using 1
        push_cast
        ring)
      (fun x _ => by
        convert (hasDerivAt_id' x).pow (m+1) using 1
        push_cast
        ring)
      ((by fun_prop : Continuous (fun x => -((n:ℝ)+1)*(t-x)^n)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ => ((m:ℝ)+1)*x^m)).intervalIntegrable _ _)
    simp_rw [show ∀ x : ℝ, (t-x)^(n+1) * (((m:ℝ)+1)*x^m) =
        ((m:ℝ)+1) * (x^m * (t-x)^(n+1)) by intro x; ring,
      show ∀ x : ℝ, -((n:ℝ)+1) * (t-x)^n * x^(m+1) =
        -((n:ℝ)+1) * (x^(m+1) * (t-x)^n) by intro x; ring,
      intervalIntegral.integral_const_mul,ih] at h
    rw [show m+1+n = m+(n+1) by omega,Nat.factorial_succ m] at h
    push_cast at h
    simp only [sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul,
      sub_zero,zero_sub,neg_mul,neg_neg] at h
    apply mul_left_cancel₀ (show (m : ℝ)+1 ≠ 0 by positivity)
    rw [h,Nat.factorial_succ n]
    push_cast
    ring

@[fun_prop] theorem measurable_weight (d n : ℕ) : Measurable (fun t => weight d t n) := by
  unfold weight
  fun_prop

theorem weight_integral (d m n : ℕ) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc (0:ℝ) t, weight d s.toNNReal m * weight d ((t:ℝ)-s).toNNReal n =
      weight d t (m+n+1) := by
  let c := exp (-(d:ℝ)*t) / (m.factorial * (n.factorial:ℝ))
  let f := fun s : ℝ => c * (s^m * ((t:ℝ)-s)^n)
  have hc : 0 ≤ c := by unfold c; positivity
  have hf : Continuous f := by unfold f; fun_prop
  have hn : ∀ᵐ s ∂volume.restrict (Set.Ioc (0:ℝ) t), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hc (mul_nonneg (pow_nonneg hs.1.le _) (pow_nonneg (sub_nonneg.mpr hs.2) _))
  have hi : IntegrableOn f (Set.Ioc (0:ℝ) t) := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h : (∫ s in Set.Ioc (0:ℝ) t, f s) =
      exp (-(d:ℝ)*t) * (t:ℝ)^(m+n+1) / (m+n+1).factorial := by
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    unfold f c
    rw [intervalIntegral.integral_const_mul,moment]
    field_simp
  rw [show weight d t (m+n+1) = _ from congrArg ENNReal.ofReal h.symm,
    ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [weight,weight,← ENNReal.ofReal_mul (by positivity),
    Real.coe_toNNReal _ hs.1.le, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
  unfold f c
  rw [show -(d:ℝ)*t = -(d:ℝ)*s + -(d:ℝ)*((t:ℝ)-s) by ring,exp_add]
  congr 1
  ring

def pairSum (B : Box) (F : Pair → ℝ≥0∞) (m n : ℕ) :=
  ∑ r ∈ words B m, ∑ s ∈ words B n, F (r,s)

theorem sum_succ {x : ℤ} {B : Box} (hx : x ∈ B) (n : ℕ) (F : Pair → ℝ≥0∞) :
    ∑ r ∈ words B (n+1), total x F r =
      ∑ m ∈ Finset.range (n+1), pairSum B F m (n-m) := by
  induction n generalizing F with
  | zero =>
    rw [words_sum_succ]
    simp_rw [total_cons]
    simp [words,pairSum,total,cuts,hx]
  | succ n ih =>
    rw [words_sum_succ,Finset.sum_range_succ']
    simp_rw [total_cons,Finset.sum_add_distrib,ih, ← Finset.ite_sum_zero,
      Finset.sum_ite_eq',ite_eq_left hx,Nat.sub_zero]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Nat.succ_sub_succ_eq_sub,pairSum,words_sum_succ]
      rfl
    · simp [pairSum,words]

theorem box_series {x : ℤ} {B : Box} (hx : x ∈ B) (t : ℝ≥0) (F : Pair → ℝ≥0∞) :
    ∫⁻ p, F (atBox B p) ∂law x t =
      ∑' m, ∑' n, weight B.card t (m+n+1) * pairSum B F m n := by
  rw [lintegral_box hx,history_integral,double_sum,tsum_eq_zero_add' CompleteLattice.summable]
  simp only [show ∑ r ∈ words B 0, total x F r = 0 by simp [words,total,cuts],mul_zero,zero_add]
  refine tsum_congr fun n => ?_
  rw [sum_succ hx,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]

def cutsLaw (t : ℝ≥0) (s : ℝ) : Measure Slices :=
  (clocks s.toNNReal).prod (clocks ((t:ℝ)-s).toNNReal)

instance (t : ℝ≥0) (s : ℝ) : IsProbabilityMeasure (cutsLaw t s) := by
  unfold cutsLaw
  infer_instance

theorem slices_series (t : ℝ≥0) (s : ℝ) (B : Box) (F : Pair → ℝ≥0∞) :
    ∫⁻ p, F (atBox B p) ∂cutsLaw t s =
      ∑' m, ∑' n, (weight B.card s.toNNReal m * weight B.card ((t:ℝ)-s).toNNReal n)
        * pairSum B F m n := by
  have h : MeasurePreserving (atBox B) (cutsLaw t s)
      ((historyLaw B s.toNNReal).prod (historyLaw B ((t:ℝ)-s).toNNReal)) :=
    (clocks_in _ B).prod (clocks_in _ B)
  rw [h.lintegral_comp .of_discrete,lintegral_prod _ Measurable.of_discrete.aemeasurable,
    history_integral]
  refine tsum_congr fun m => ?_
  simp_rw [history_integral]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Finset.mul_sum,mul_assoc]
  rfl

theorem box_integral {x : ℤ} {B : Box} (hx : x ∈ B) (t : ℝ≥0) (F : Pair → ℝ≥0∞) :
    ∫⁻ p, F (atBox B p) ∂law x t =
      ∫⁻ s in Set.Ioc (0:ℝ) t, ∫⁻ p, F (atBox B p) ∂cutsLaw t s := by
  rw [box_series hx]
  simp_rw [slices_series]
  have hm (m n : ℕ) : Measurable (fun s : ℝ =>
      weight B.card s.toNNReal m * weight B.card ((t:ℝ)-s).toNNReal n *
        pairSum B F m n) :=
    (((measurable_weight _ _).comp (by fun_prop)).mul
      ((measurable_weight _ _).comp (by fun_prop))).mul measurable_const
  rw [lintegral_tsum (fun m => (Measurable.tsum (hm m)).aemeasurable)]
  refine tsum_congr fun m => ?_
  rw [lintegral_tsum (fun n => (hm m n).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_mul_const _ (by fun_prop),weight_integral]

end Marks

end Response

end
end KPZ
