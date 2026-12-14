module

public import KPZ.Lattice.Loss
public import KPZ.Entropy.Choices

@[expose] public section

namespace KPZ.Lattice

open Penalty Resample Entropy MeasureTheory ProbabilityTheory
noncomputable section

variable {S : Finset Point} {B : ℝ} {z : Point} {L : ℕ}

theorem reward_self (hB : 0 < B) :
    SelfBound (fun x => reward S z L B x / B) (L+1) := by
  refine ⟨(reward_measurable _ _ _ _).div_const _, fun x => (div_le_iff₀ hB).mpr
    (le_trans (le_abs_self _) (reward_bound hB.le x)), ?_, ?_⟩
  · intro i x
    obtain ⟨T,ht,h,he⟩ := maximum_achieved S z L (trim S B x)
    refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right (reward_decrease _ _) hB.le),?_⟩
    rw [← sub_div,div_le_one hB]
    apply (reward_drop x ht h he i).trans
    split
    · exact trim_upper hB.le _ _
    exact hB.le
  intro x
  obtain ⟨T,ht,h,he⟩ := maximum_achieved S z L (trim S B x)
  simp only [← sub_div, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hB.le
  apply (Finset.sum_le_sum fun i _ => reward_drop x ht h he i).trans
  rw [Finset.univ_eq_attach, Finset.sum_attach S (fun y => if y ∈ T then trim S B x y else 0)]
  have hf : S.filter (fun y => y ∈ T) = T := by
    ext y
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hy => ht hy))
  rw [← Finset.sum_filter,hf,reward,he]

theorem IndependentOn.moment_maximum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Point → Ω → ℝ} (h : IndependentOn μ Z S)
    (hZ : ∀ y ∈ S, Measurable (Z y)) (hB : 0 < B)
    (hb : ∀ y ∈ S, ∀ ω, Z y ω ∈ Set.Icc 0 B) (z L) :
    Moment μ (fun ω => maximum S z L (fun y => Z y ω)) B := by
  let ν (i : S) := μ.map (Z i)
  have hm (i : S) := (hZ i i.prop).aemeasurable (μ := μ)
  have (i : S) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).mpr inferInstance
  have hg : Measurable (fun (ω : Ω) (i : S) => Z i ω) :=
    measurable_pi_iff.mpr (fun i => hZ i i.prop)
  have he : μ.map (fun (ω : Ω) (i : S) => Z i ω) = Measure.pi ν :=
    iIndepFun.map_fun_eq_pi_map hm h
  apply (reward_self (S := S) (z := z) (L := L) hB).moment hg he
  intro ω
  exact congrArg (· / B) (reward_eq (f := fun y => Z y ω) (fun y hy => hb y hy ω) z L)

end
end KPZ.Lattice
