module

public import KPZ.ReferenceSpatial.Reduction
public import KPZ.ReferenceSpatial.Confinement

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Spatial Comparison.Endpoint
variable {Q : FieldLaw} {τ : Time} {γ : ProbabilityMeasure Realization} {ι : Type} [Fintype ι]
variable {lft rgt : ι → ℝ} {L ε δ : ℝ}

theorem shape_floor (hq : QuadraticShape Q) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ τ : Time, ∀ u : ℝ, 1 ≤ u →
      Except (Q : Measure Passage) (C*exp (-u))
        (fun F => -(C*u^p*canonicalHeight τ) ≤ fieldAt F 0 τ.val τ.property 0 0) := by
  obtain ⟨C,p,hC,hp,h⟩ := hq 1 zero_lt_one
  have h₂ : C ≤ C*2^p := le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow (by norm_num) (by linarith))
  refine ⟨C*2^p,p,hC.trans h₂,hp,fun τ u hu => ?_⟩
  apply ((h τ 0 u hu).mono (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)).imp
  intro F hF
  have hh := (abs_le.mp (hF 0 0 0 (Or.inl rfl))).1
  simp only [squareCost_apply,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,
    abs_zero,zero_add,add_zero] at hh
  apply le_trans _ hh
  rw [neg_le_neg_iff,mul_assoc C (2^p),← Real.mul_rpow (by norm_num) (by linarith)]
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hℓ : log 2 ≤ 2-1 := log_le_sub_one_of_pos (by norm_num)
  have hv := canonicalHeight_pos τ
  have h₀ : 0 ≤ C := by linarith
  have h₁ : 0 ≤ p := by linarith
  have h₃ : 0 ≤ u := by linarith
  gcongr
  linarith

theorem lattice_floor (h : Coupled Q τ γ) (hC : 1 ≤ C) (hp : 1 ≤ p) (hu : 1 ≤ u)
    (hf : Except (Q : Measure Passage) (C*exp (-u))
      (fun F => -(C*u^p*canonicalHeight τ) ≤ fieldAt F 0 τ.val τ.property 0 0)) :
    ∀ᶠ n in atTop, Except field ((C+1)*exp (-u)) (fun z =>
      -2*((C*u^p)*(2*canonicalHeight τ*n)) ≤
        Reference.point z 0 (2*half τ.val n) (half τ.val n)) := by
  have ha := canonicalHeight_pos τ
  filter_upwards [discrete_convergence h 0 0 ha (exp_pos (-u)),eventually_gt_atTop 0]
    with n hn hn'
  let P (z : Environment) :=
    -2*((C*u^p)*(2*canonicalHeight τ*n)) ≤ Reference.point z 0 (2*half τ.val n) (half τ.val n)
  have hm : MeasurableSet {z | ¬ P z} :=
    (measurableSet_le measurable_const (continuous_point _ _ _).measurable).compl
  change field.real {z | ¬ P z} ≤ _
  rw [← (h.lattice n).measureReal_preimage hm.nullMeasurableSet]
  change Except (γ : Measure Realization) _ (fun v => P (v.1 n))
  rw [add_mul,one_mul]
  apply ((hf.pull h.landscape).and hn).imp
  rintro v ⟨hv,he⟩
  have hl := (abs_lt.mp he).1
  simp only [discrete,Reference.kernel,Rat.cast_zero,site,zero_mul,Int.floor_zero,add_zero] at hl
  have hb : 1 ≤ C*u^p := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow hu (by linarith))
  unfold P
  rw [← div_le_div_iff_of_pos_right (show (0:ℝ) < 2*n by positivity)]
  rw [show -2*(C*u^p*(2*canonicalHeight τ*n))/(2*n) =
      -2*(C*u^p*canonicalHeight τ) by field_simp]
  linarith only [hl,hv,mul_le_mul_of_nonneg_right hb ha.le]

end
end KPZ.ReferenceSpatial
