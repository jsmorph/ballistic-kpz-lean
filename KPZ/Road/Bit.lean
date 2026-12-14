module

public import KPZ.Road.Inputs
public import KPZ.IndependentProducts
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace KPZ.Road

open MeasureTheory Real ProbabilityTheory Penalty
open scoped NNReal ENNReal
noncomputable section

variable {Λ : ℕ} {p q : Point}

def setBit (p : Point) (b : Bool) (ω : Inputs) : Inputs :=
  (fun j x => if (j,x) = p then b else ω.1 j x,ω.2)

@[simp] theorem setBit_labels (p : Point) (b : Bool) (ω : Inputs) :
    (setBit p b ω).2 = ω.2 := rfl

@[simp] theorem setBit_eq (p : Point) (b : Bool) (ω : Inputs) :
    (setBit p b ω).1 p.1 p.2 = b := by simp [setBit]

@[simp] theorem setBit_ne (h : q ≠ p) (b : Bool) (ω : Inputs) :
    (setBit p b ω).1 q.1 q.2 = ω.1 q.1 q.2 := by simp [setBit,h]

theorem setBit_agree (h : q ≠ p) (b : Bool) (ω : Inputs) :
    Agree (setBit p b ω) ω q := ⟨setBit_ne h b ω,rfl⟩

theorem setBit_same {b : Bool} {ω : Inputs} (h : ω.1 p.1 p.2 = b) :
    setBit p b ω = ω := by
  refine Prod.ext ?_ rfl
  funext j x
  by_cases he : (j,x) = p
  · subst p
    exact (setBit_eq _ _ _).trans h.symm
  exact setBit_ne (q := (j,x)) he b ω

@[fun_prop] theorem measurable_setBit (p : Point) (b : Bool) : Measurable (setBit p b) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun x => ?_)
    measurable_snd
  split <;> fun_prop

def bit (p : Point) (ω : Inputs) : Bool := ω.1 p.1 p.2

@[fun_prop] theorem measurable_bit (p : Point) : Measurable (bit p) := by
  unfold bit
  fun_prop

theorem bit_independent (Λ : ℕ) : iIndepFun bit (inputs Λ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  let X (p : Point) (z : Environment) := z p.1 p.2
  have h (p : Point) (hp : p ∈ S) : MeasurableSet (X p ⁻¹' A p) :=
    (hA p hp).preimage (by unfold X; fun_prop)
  have hm : MeasurableSet (⋂ p ∈ S, X p ⁻¹' A p) := MeasurableSet.biInter S.countable_toSet h
  have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (world_independent Λ) S hA
  change world Λ (⋂ p ∈ S, X p ⁻¹' A p) = _ at hi
  rw [← (bits_law Λ).measure_preimage hm.nullMeasurableSet] at hi
  simp only [Set.preimage_iInter,Set.preimage_preimage] at hi
  exact hi.trans (Finset.prod_congr rfl fun p hp =>
    ((bits_law Λ).measure_preimage (h p hp).nullMeasurableSet).symm)

private def fillBit (p : Point) (b : Bool) (z : {q : Point // q ≠ p} → Bool) :
    Environment := fun j x => if h : (j,x) = p then b else z ⟨(j,x),h⟩

theorem bit_indep_setBit (Λ : ℕ) (p : Point) (b : Bool) :
    IndepFun (bit p) (setBit p b) (inputs Λ) := by
  have hi := (world_independent Λ).indepFun_set {p} {q | q ≠ p}
    (by simp) (fun _ => by fun_prop)
  have he : Measurable (fillBit p b) := by
    refine Measurable.of_eval fun j => Measurable.of_eval fun x => ?_
    unfold fillBit
    split <;> fun_prop
  have hf := hi.comp (measurable_pi_apply ⟨p,rfl⟩) he
  have hg := independent_products hf (indepFun_const_left (μ := labels) false id)
    (by simp only [Function.comp_def]; fun_prop) (he.comp (by fun_prop))
    measurable_const measurable_id
  exact hg.comp measurable_fst measurable_id

def density (Λ : ℕ) : ℝ := 1 - exp (-(tau Λ : ℝ))

theorem bit_one (Λ : ℕ) (p : Point) :
    (inputs Λ).real {ω | bit p ω = true} = density Λ := by
  have hm : MeasurableSet {z : Layer | z p.2 = true} :=
    (measurableSet_singleton _).preimage (measurable_pi_apply p.2)
  exact (((world_layer Λ p.1).comp (bits_law Λ)).measureReal_preimage
    hm.nullMeasurableSet).trans (layer_one Λ _)

theorem density_estimate (hΛ : 0 < Λ) :
    1/2 ≤ density Λ * (Λ:ℝ)^10 ∧ density Λ * (Λ:ℝ)^10 ≤ 1 := by
  have hl : (1:ℝ) ≤ (Λ:ℝ)^10 := one_le_pow₀ (by exact_mod_cast hΛ)
  have hτ : (tau Λ : ℝ) * (Λ:ℝ)^10 = 1 := by
    rw [tau,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_natCast,inv_mul_cancel₀ (by positivity)]
  have he := add_one_le_exp (tau Λ : ℝ)
  rw [density,exp_neg]
  constructor
  · rw [sub_mul,one_mul,le_sub_comm,inv_mul_le_iff₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_right he (by linarith))
    have ht : (tau Λ : ℝ) ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < (Λ:ℝ)^10 by positivity)
      linarith
    linarith
  rw [← exp_neg]
  exact (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-(tau Λ : ℝ))] :
    1-exp (-(tau Λ : ℝ)) ≤ (tau Λ : ℝ)) (by positivity)).trans_eq hτ

end
end KPZ.Road
