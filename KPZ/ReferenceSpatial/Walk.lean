module

public import KPZ.Reference.DiagonalTail

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Response (walk)
variable {β : Rate}

def centered : Rate := ⟨1/2,by constructor <;> norm_num⟩

def Towards (β : Rate) (D : ℝ) (i : ℤ) : Prop :=
  (0 ≤ i ∧ β.val = 1/2+1/(4*D)) ∨ (i ≤ 0 ∧ β.val = 1/2-1/(4*D))

theorem rates (hD : 2 ≤ D) :
    ∃ β₁ β₂ : Rate, β₁.val = 1/2+1/(4*D) ∧ β₂.val = 1/2-1/(4*D) := by
  have hd : 0 < D := by linarith
  have hp : 0 < 1/(4*D) := by positivity
  have hu : 1/(4*D) ≤ (1:ℝ)/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨⟨_,by constructor <;> linarith⟩,⟨_,by constructor <;> linarith⟩,rfl,rfl⟩

theorem Towards.bound (h : Towards β D i) (hD : 2 ≤ D) :
    |2*β.val-1| ≤ 1/(2*D) := by
  have hd : 0 < D := by linarith
  rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rw [abs_le,h] <;>
    constructor <;> field_simp <;> linarith

theorem Towards.factor_le (h : Towards β D i) (hD : 2 ≤ D) :
    factor β centered ≤ exp (-(1/(4*D^2))) := by
  have hd : 0 < D := by linarith
  refine le_trans ?_ (add_one_le_exp _)
  unfold factor centered
  rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> dsimp <;>
    exact le_of_eq (by field_simp; ring)

theorem step_transform (β : Rate) (I : Finset ℤ) :
    (∫⁻ x : Row, Reference.weight (centered.val-β.val) (∑ j ∈ I, x j) ∂iid (stepLaw β)) =
      ENNReal.ofReal (factor β centered ^ I.card) := by
  simpa using tilt_rows β centered (I := I) (f := fun _ => 1) measurable_const
    (fun _ _ _ => rfl)

theorem Towards.walk_transform (h : Towards β D i) :
    (∫⁻ x, Reference.weight (-(1/(4*D))) (walk i x) ∂iid (stepLaw β)) =
      ENNReal.ofReal (factor β centered ^ i.natAbs) := by
  rcases h with ⟨hi,hb⟩|⟨hi,hb⟩
  · have he (x : Row) : walk i x = ∑ j ∈ Finset.Ioc 0 i, x j := by
      simpa using Response.walk_sub hi x
    have ht := step_transform β (Finset.Ioc 0 i)
    rw [Int.card_Ioc,show (i-0).toNat = i.natAbs by omega,
      show centered.val-β.val = -(1/(4*D)) by rw [hb];unfold centered;dsimp;ring] at ht
    simp_rw [he]
    exact ht
  have he (x : Row) : Reference.weight (-(1/(4*D))) (walk i x) =
      Reference.weight (centered.val-β.val) (∑ j ∈ Finset.Ioc i 0, x j) := by
    rw [← Response.walk_sub hi,Response.walk_zero,zero_sub,
      show centered.val-β.val = 1/(4*D) by rw [hb];unfold centered;dsimp;ring,Reference.weight,Reference.weight]
    congr 2
    ring
  simp_rw [he,step_transform,Int.card_Ioc,show (0-i).toNat = i.natAbs by omega]

theorem Towards.walk_lower (h : Towards β D i) (hD : 2 ≤ D)
    (hi : (R+8)*D^2 ≤ |(i:ℝ)|) :
    (iid (stepLaw β)).real {x | walk i x < R*D} ≤ 1/4 := by
  have hd : 0 < D := by linarith
  let F (x : Row) := Reference.weight (-(1/(4*D))) (walk i x)
  have hm : Measurable F := by unfold F;fun_prop
  have hh := mul_meas_ge_le_lintegral (μ := iid (stepLaw β)) hm (ENNReal.ofReal (exp (-R/4)))
  have he : ∫⁻ x, F x ∂iid (stepLaw β) = ENNReal.ofReal (factor β centered ^ i.natAbs) :=
    h.walk_transform
  rw [he] at hh
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal
    (pow_nonneg (factor_pos _ _).le _)] at ht
  have ha : {x | walk i x < R*D} ⊆ {x | ENNReal.ofReal (exp (-R/4)) ≤ F x} := by
    intro x hx
    change walk i x < R*D at hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    field_simp
    linarith
  refine (measureReal_mono ha (measure_ne_top _ _)).trans ?_
  apply le_of_mul_le_mul_left _ (exp_pos (-R/4))
  refine ht.trans ((pow_le_pow_left₀ (factor_pos _ _).le (h.factor_le hD) _).trans ?_)
  rw [← Real.exp_nat_mul]
  have h₁ : (i.natAbs:ℝ) = |(i:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have h₂ : (i.natAbs:ℝ) * -(1/(4*D^2)) ≤ -R/4 + (-2) := by
    rw [h₁];field_simp
    linarith only [hi]
  refine (Real.exp_le_exp.mpr h₂).trans ?_
  rw [Real.exp_add,Real.exp_neg 2]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hx : (4:ℝ) ≤ exp 2 := by rw [show (2:ℝ) = 1+1 by norm_num,exp_add];nlinarith [exp_one_gt_d9]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hx

end
end KPZ.ReferenceSpatial
