module

public import KPZ.RoadLower.Flags

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory
open scoped Witness Classical

open Activation

variable {ι β : Type*} [Fintype ι] [Fintype β] {μ : β → ℝ}
  {F : Set Inputs} {ρ a : ℝ}

theorem tilted_bit (hμ : ∀ v, 0 ≤ μ v) (hs : ∑ v, μ v = 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {f : β → ℝ} (hf : ∀ v, f v = 0 ∨ f v = 1) :
    ∑ v, μ v*exp (-ρ*f v) ≤ exp (-ρ/2 * ∑ v, μ v*f v) := by
  have he : exp (-ρ) ≤ 1-ρ/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hi := mul_le_mul_of_nonneg_right (add_one_le_exp ρ) (by linarith : 0 ≤ 1-ρ/2)
    nlinarith only [hi,mul_nonneg hρ (sub_nonneg.mpr hρ')]
  calc
    _ ≤ ∑ v, (μ v + -ρ/2*(μ v*f v)) := by
      apply Finset.sum_le_sum
      intro v _
      rcases hf v with h|h
      · simp [h]
      rw [h,mul_one,mul_one]
      linarith only [mul_le_mul_of_nonneg_left he (hμ v)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,hs,← Finset.mul_sum,add_comm]
      exact add_one_le_exp _

def trial (μ : β → ℝ) (v : ι → β) := ∏ i, μ (v i)

omit [Fintype β] in
theorem trial_nonneg (hμ : ∀ v, 0 ≤ μ v) (v : ι → β) : 0 ≤ trial μ v :=
  Finset.prod_nonneg fun _ _ => hμ _

theorem trial_sum (ι : Type*) [Fintype ι] [DecidableEq ι] (hs : ∑ v, μ v = 1) :
    ∑ v : ι → β, trial μ v = 1 := by
  rw [show (∑ v : ι → β, trial μ v) = ∏ _i : ι, ∑ v, μ v from
    (Fintype.prod_sum (κ := fun _ : ι => β) (fun _ => μ)).symm]
  simp [hs]

variable [DecidableEq ι]

theorem success (hμ : ∀ v, 0 ≤ μ v) (hs : ∑ v, μ v = 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {f : ι → β → ℝ} (hf : ∀ i v, f i v = 0 ∨ f i v = 1)
    (ha : 4*a ≤ ρ*∑ i, ∑ v, μ v*f i v) :
    1-exp (-a) ≤ ∑ v, trial μ v * if a ≤ ρ*∑ i, f i (v i) then 1 else 0 := by
  let Y (v : ι → β) := ρ*∑ i, f i (v i)
  have hb : ∑ v, trial μ v * exp (-Y v) ≤ exp (-2*a) := by
    have he (v : ι → β) :
        trial μ v * exp (-Y v) = ∏ i, μ (v i)*exp (-ρ*f i (v i)) := by
      unfold Y
      rw [trial,← neg_mul,Finset.mul_sum,exp_sum,Finset.prod_mul_distrib]
    simp only [he]
    rw [← Fintype.prod_sum (κ := fun _ : ι => β) (fun i v => μ v*exp (-ρ*f i v))]
    calc
      _ ≤ ∏ i, exp (-ρ/2 * ∑ v, μ v*f i v) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg
          (fun _ _ => mul_nonneg (hμ _) (exp_pos _).le))
        exact fun i _ => tilted_bit hμ hs hρ hρ' (hf i)
      _ ≤ _ := by
        rw [← exp_sum,← Finset.mul_sum]
        exact exp_le_exp.mpr (by linarith only [ha])
  have hc : ∑ v, trial μ v * (1-exp a * exp (-Y v)) ≤
      ∑ v, trial μ v * if a ≤ Y v then 1 else 0 := by
    apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (trial_nonneg hμ v)
    split
    · exact sub_le_self _ (by positivity)
    next hv =>
      rw [← exp_add,sub_nonpos,one_le_exp_iff]
      linarith
  simp only [mul_sub,mul_one,mul_left_comm (trial μ _) (exp a),Finset.sum_sub_distrib,
    ← Finset.mul_sum,trial_sum ι hs] at hc
  apply le_trans _ hc
  apply sub_le_sub_left
  exact (mul_le_mul_of_nonneg_left hb (exp_pos a).le).trans
    (by rw [← exp_add,show a+ -2*a= -a by ring])

theorem score_total (Λ : ℕ) (hμ : ∀ v, 0 ≤ μ v)
    {U : (ι → β) → Set Inputs} (hu : ∀ v, MeasurableSet (U v)) (hf : MeasurableSet F)
    (he : ∀ᵐ ω ∂inputs Λ, ω ∈ F → a ≤ ∑ v, trial μ v * ind (U v) ω) :
    a*(inputs Λ).real F ≤ ∑ v, trial μ v * (inputs Λ).real (U v) := by
  have hi (v) := ((unit_ind (hu v)).int Λ).const_mul (trial μ v)
  have hh : (fun ω => a*ind F ω) ≤ᵐ[inputs Λ] fun ω => ∑ v, trial μ v * ind (U v) ω := by
    filter_upwards [he] with ω hω
    by_cases h : ω ∈ F
    · rw [ind_eq,ite_eq_left h,mul_one]
      exact hω h
    rw [ind_eq,ite_eq_right h,mul_zero]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (trial_nonneg hμ _)
      (((unit_ind (hu v)).bounds ω).1)
  have hx := integral_mono_ae (((unit_ind hf).int Λ).const_mul a)
    (integrable_finsetSum _ (fun v _ => hi v)) hh
  rw [integral_const_mul,integral_ind hf,integral_finsetSum _ (fun v _ => hi v)] at hx
  simp only [integral_const_mul,integral_ind (hu _)] at hx
  exact hx

end
end KPZ.RoadLower
