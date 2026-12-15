module

public import KPZ.AiryOne.Fredholm.Envelope
public import KPZDirectedLandscape.Airy.Decay.FixedLine
public import KPZDirectedLandscape.Airy.Derivatives.Differentiate

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {m k : ℕ} {x y u v A B c M : ℝ} {ξ b : Fin m → ℝ}

open Real Fredholm

theorem extended_eq (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    kernel ξ = assemble common ξ hξ := by
  funext w z
  simp only [kernel,extended,assemble,orderedHeat,hξ.lt_iff_lt]
  split <;> rfl

theorem heat_scale (hc : 0 < c) (h : x < y) (u v : ℝ) :
    1/c * (exp (-((u/c-v/c)^2)/(4*(y/c^2-x/c^2))) /
      √(4*π*(y/c^2-x/c^2))) =
    exp (-((u-v)^2)/(4*(y-x))) / √(4*π*(y-x)) := by
  have h₁ : 0 < y-x := sub_pos.mpr h
  have he : -((u/c-v/c)^2)/(4*(y/c^2-x/c^2)) = -((u-v)^2)/(4*(y-x)) := by
    rw [← sub_div,← sub_div,div_pow,← neg_div,← mul_div_assoc]
    field_simp
  rw [he,← sub_div,← mul_div_assoc (4*π),Real.sqrt_div (by positivity),Real.sqrt_sq hc.le]
  field_simp

theorem scaled_eq (hc : 0 < c) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    scaled c ξ = assemble (scaledCommon c) ξ hξ := by
  funext w z
  simp only [scaled,kernel,extended,resize,assemble,scaledCommon,
    div_lt_div_iff_of_pos_right (pow_pos hc 2),hξ.lt_iff_lt,orderedHeat]
  rw [mul_sub]
  split
  next hij =>
    rw [heat_scale hc (hξ hij)]
    rfl
  rw [mul_zero]

theorem common_fast : Fast (fun _ => common) := by
  intro x y _
  filter_upwards [eventually_ge_atTop (1-(y-x))] with M hM
  let d := M+(y-x)
  have h₁ : 1 ≤ d := by unfold d; linarith
  have hd : 0 < d := zero_lt_one.trans_le h₁
  refine ⟨√π/(2*π)*exp (d^3/3-d*(y-x)^2+2*(y-x)^3/3),by positivity,?_⟩
  filter_upwards with n u v _ _
  have he := Airy.abs_airyAi_le_gaussian_line ⟨d,hd⟩ h₁ (u+v+(y-x)^2)
  rw [common,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  simp only [mul_assoc,← exp_add,d]
  exact le_of_eq (by ring_nf)

theorem measurable_kernel (ξ : Fin m → ℝ) :
    Measurable (Function.uncurry (kernel ξ)) := by
  have hm : Measurable ξ := Measurable.of_discrete
  have ha := Airy.contDiff_airyAi.continuous.measurable
  change Measurable (fun w : Tag m × Tag m => extended (ξ w.1.1) (ξ w.2.1) w.1.2 w.2.2)
  unfold extended common
  apply Measurable.sub
  · exact (ha.comp (by fun_prop)).mul (by fun_prop)
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) _ measurable_const
  exact Measurable.div (by fun_prop) (Real.continuous_sqrt.measurable.comp (by fun_prop))

theorem isAdmissible (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    let : SigmaFinite (fredholmMeasure b) := sigmaFinite_fredholmMeasure b
    IsAdmissible (fredholmMeasure b) (kernel ξ) := by
  obtain ⟨C,hC,he⟩ := envelope common_fast ξ b hξ
  rw [← extended_eq ξ hξ] at he
  exact (series_limit (F:=fun _ => kernel ξ) (K:=kernel ξ) b (fun _ => measurable_kernel ξ)
    (fun _ _ => tendsto_const_nhds) hC he).1

end
end KPZ.AiryOne
