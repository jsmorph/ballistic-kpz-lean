module

public import KPZ.Response.GaussianTilt
public import KPZ.Response.GainData

@[expose] public section

namespace KPZ.ResponseTilt

open Response ProbabilityTheory MeasureTheory Real
open scoped NNReal
noncomputable section

variable {V : ℝ≥0} {G : Heights → ℝ}

private theorem shift_one (hV : 0 < V) (i : ℤ) (p : ℝ) (hG : Measurable G) :
    (∫ x, G (fun j => if j = i then x j + p else x j) ∂walkLaw V) =
      ∫ x, G x * exp (p*x i/V - p^2/(2*V)) ∂walkLaw V := by
  let S := ({i} : Set ℤ)ᶜ
  let W (x : Heights) := S.domRestrict x
  let join (z : (S → ℝ) × ℝ) (j : ℤ) := if h : j = i then z.2 else z.1 ⟨j,h⟩
  have hi : IndepFun W (fun x : Heights => x i) (walkLaw V) :=
    ((walk_independent V).indepFun_set S {i} disjoint_compl_left
      (fun j => measurable_pi_apply j)).comp measurable_id
        (measurable_pi_apply (⟨i,rfl⟩ : ({i} : Set ℤ)))
  have hz : MeasurePreserving (fun x : Heights => x i) (walkLaw V) (gaussianReal 0 V) :=
    measurePreserving_eval_infinitePi (fun _ : ℤ => gaussianReal 0 V) i
  have hj : Measurable join := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · simp only [join,dite_eq_left h]
      exact measurable_snd
    simp only [join,dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_fst
  have h₀ (x : Heights) : join (W x,x i) = x := by
    funext j
    by_cases h : j = i <;> simp [join,h,W]
  have h₁ (x : Heights) : join (W x,x i+p) = fun j => if j = i then x j+p else x j := by
    funext j
    by_cases h : j = i <;> simp [join,h,W]
  have h := tiltedMean_shift hV (show Measurable W from S.measurable_restrict) hz hi
    (hG.comp hj) (p/V)
  have hv := NNReal.coe_pos.mpr hV
  have hp : (V:ℝ)*(p/V) = p := by field_simp
  simp only [tiltedMean,Function.comp_apply,h₀,hp,h₁] at h
  apply (mul_right_inj' (exp_ne_zero ((V:ℝ)*(p/V)^2/2))).mp
  rw [← h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm,← exp_add]
  congr 2
  field_simp
  ring

private theorem shift_finset (hV : 0 < V) (S : Finset ℤ) (p : ℝ) (hG : Measurable G) :
    (∫ x, G (fun j => if j ∈ S then x j + p else x j) ∂walkLaw V) =
      ∫ x, G x * exp (∑ j ∈ S, (p*x j/V - p^2/(2*V))) ∂walkLaw V := by
  induction S using Finset.induction_on generalizing G with
  | empty => simp
  | @insert i S hi ih =>
    let H (x : Heights) (j : ℤ) := if j ∈ S then x j + p else x j
    have hm : Measurable H := by
      refine Measurable.of_eval fun j => ?_
      by_cases h : j ∈ S <;> simp only [H,h,↓reduceIte] <;> fun_prop
    have he (x : Heights) :
        (fun j => if j ∈ insert i S then x j + p else x j) =
        H (fun j => if j = i then x j + p else x j) := by
      funext j
      by_cases h : j = i <;> simp [H,h,hi]
    have he' (x : Heights) : H x i = x i := ite_eq_right hi
    have h := ih (G := fun x => G x * exp (p*x i/V - p^2/(2*V))) (by fun_prop)
    simp_rw [he]
    refine (shift_one hV i p (hG.comp hm)).trans ?_
    simp only [Function.comp_apply]
    change (∫ x, G (H x) * exp (p*H x i/V - p^2/(2*V)) ∂walkLaw V) = _ at h
    simp_rw [he'] at h
    rw [h]
    simp only [Finset.sum_insert hi,exp_add,mul_assoc]

theorem shift (hV : 0 < V) (R : ℕ) (p : ℝ) {G : Heights → ℝ} (hG : Measurable G) :
    (∫ x, G (fun j => if j ∈ edges 0 R then x j + p else x j) ∂walkLaw V) =
      ∫ x, G x * exp (p*endpointGap walk R x/V - R*p^2/V) ∂walkLaw V := by
  have hc : (edges 0 R).card = 2*R := by rw [edges,Int.card_Ioc]; omega
  rw [shift_finset hV _ p hG]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat,endpointGap_walk]
  ring_nf

end
end KPZ.ResponseTilt
