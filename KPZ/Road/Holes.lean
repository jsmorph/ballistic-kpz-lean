module

public import KPZ.Road.Bit

@[expose] public section

namespace KPZ.Road

open MeasureTheory Real ProbabilityTheory Penalty
open scoped NNReal ENNReal
noncomputable section

variable {Λ m : ℕ} {P : ℕ → Point}

theorem all_occupied (Λ : ℕ) (hP : Function.Injective P) (S : Finset ℕ) :
    (inputs Λ).real {ω | ∀ i ∈ S, bit (P i) ω = true} = density Λ ^ S.card := by
  have hi := (bit_independent Λ).precomp hP
  have h := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi S
    (sets := fun _ => {true}) (fun _ _ => measurableSet_singleton _)
  have he : {ω | ∀ i ∈ S, bit (P i) ω = true} =
      ⋂ i ∈ S, bit (P i) ⁻¹' {true} := by ext; simp
  rw [he,Measure.real,h,ENNReal.toReal_prod,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i _ => bit_one Λ (P i)

theorem density_small (hΛ : 3 ≤ Λ) :
    0 ≤ density Λ ∧ density Λ ≤ (1/100:ℝ)^2 := by
  have hd : 0 ≤ density Λ := sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))
  have hl : (3:ℝ)^10 ≤ (Λ:ℝ)^10 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hΛ) 10
  refine ⟨hd,?_⟩
  linarith [mul_le_mul_of_nonneg_left hl hd,(density_estimate (by omega : 0 < Λ)).2]

def tooFewVacant (P : ℕ → Point) (m : ℕ) : Set Inputs :=
  {ω | 2*((Finset.range m).filter fun i => bit (P i) ω = false).card < m}

theorem tooFewVacant_bound (hΛ : 3 ≤ Λ) (hP : Function.Injective P) (m : ℕ) :
    (inputs Λ).real (tooFewVacant P m) ≤ (2/100:ℝ)^m := by
  let T := (Finset.range m).powerset.filter fun S => m ≤ 2*S.card
  let E (S : Finset ℕ) : Set Inputs := {ω | ∀ i ∈ S, bit (P i) ω = true}
  have hs : tooFewVacant P m ⊆ ⋃ S ∈ T, E S := by
    intro ω hω
    let S := (Finset.range m).filter fun i => ¬bit (P i) ω = false
    have hc : m ≤ 2*S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range m)
        (fun i => bit (P i) ω = false)
      rw [Finset.card_range] at h
      change 2*((Finset.range m).filter fun i => bit (P i) ω = false).card < m at hω
      unfold S
      omega
    refine Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),hc⟩,?_⟩⟩
    intro i hi
    simpa using (Finset.mem_filter.mp hi).2
  obtain ⟨hl,hu⟩ := density_small hΛ
  have he (S : Finset ℕ) (hS : S ∈ T) : (inputs Λ).real (E S) ≤ (1/100:ℝ)^m := by
    unfold E
    rw [all_occupied Λ hP]
    apply (pow_le_pow_left₀ hl hu S.card).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hS).2
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum he).trans
  have ht : T.card ≤ 2^m := (Finset.card_filter_le _ _).trans_eq
    (by rw [Finset.card_powerset,Finset.card_range])
  rw [Finset.sum_const,nsmul_eq_mul,show (2/100:ℝ) = 2*(1/100) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end
end KPZ.Road
