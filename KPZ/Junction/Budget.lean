module

public import KPZ.Junction.Extension

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

theorem ball_size (z : Point) (T : ℕ) : (Lattice.ball z T).card = (2*T+1)^2 := by
  rw [Lattice.ball,Finset.card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

theorem sum_scale_tail {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : ι → Ω → ℝ} (s : Finset ι)
    (hs : s.Nonempty) {a M u : ℝ} {p : ℕ}
    (ha : 0 < a) (hu : 0 < u)
    (ht : ∀ i ∈ s, ∀ v, 0 < v → μ.real {ω | v ≤ F i ω} ≤ M/v^p) :
    μ.real {ω | u ≤ a * ∑ x ∈ s, F x ω} ≤ s.card*M*(a*s.card)^p/u^p := by
  have hN : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  let v := u/(a*s.card)
  have hv : 0 < v := div_pos hu (mul_pos ha hN)
  let E (x : ι) := {ω | v ≤ F x ω}
  have h : {ω | u ≤ a * ∑ x ∈ s, F x ω} ⊆ ⋃ x ∈ s, E x := by
    intro ω hw
    simp only [E,Set.mem_iUnion,Set.mem_ofPred_eq]
    by_contra! hh
    have hl : ∑ x ∈ s, F x ω < ∑ _ ∈ s, v := Finset.sum_lt_sum_of_nonempty hs hh
    rw [Finset.sum_const,nsmul_eq_mul] at hl
    have hh' := mul_lt_mul_of_pos_left hl ha
    rw [← mul_assoc,show a*s.card*v = u from mul_div_cancel₀ _ (mul_pos ha hN).ne'] at hh'
    exact hh'.not_ge hw
  apply ((measureReal_mono h (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le s E)).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i hi => ht i hi v hv)).trans
  unfold v
  rw [nsmul_eq_mul,div_pow,div_div_eq_mul_div]
  exact le_of_eq (by ring)

def budgetBound (P T : ℕ) : ℝ :=
  ((2*T+1:ℕ)^2:ℕ)*lightBound P*(2*joinBound P*((2*T+1:ℕ)^2:ℕ))^32

theorem budgetBound_pos (P T : ℕ) : 0 < budgetBound P T := by
  have := lightBound_pos P
  have := joinBound_pos P
  unfold budgetBound
  positivity

namespace Setup

variable (c : Setup)

theorem localBudget_nonneg (P T : ℕ) (z : Point) (ω : Inputs) :
    0 ≤ c.localBudget P T z ω :=
  mul_nonneg (mul_nonneg (by norm_num) (joinBound_pos P).le) (c.neighborhood_nonneg _ _ _ _)

theorem localBudget_measurable (P T : ℕ) (z : Point) : Measurable (c.localBudget P T z) :=
  measurable_const.mul (Finset.measurable_fun_sum _ (fun x _ => c.light_measurable P x))

theorem localBudget_bounded (P T : ℕ) :
    ∃ M : ℝ, ∀ z ω, c.localBudget P T z ω ≤ M := by
  obtain ⟨M,hM⟩ := c.light_bounded P
  refine ⟨2*joinBound P * (((2*T+1)^2:ℕ) • M), fun z ω => ?_⟩
  have h := Finset.sum_le_card_nsmul (Lattice.ball z T)
    (fun y => c.light P y ω) M (fun _ _ => hM _ _)
  rw [ball_size] at h
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (joinBound_pos _).le)

theorem localBudget_uses (P T : ℕ) (z : Point) :
    Uses (box c.f (c.base z) (T+radius P)) (c.localBudget P T z) := by
  intro ω η he
  unfold localBudget neighborhood
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x hx => c.light_uses P x _ _ ?_)
  exact fun _ hp => he _ (box_add (c.base_near.mpr (mem_ball.mp hx)) hp)

theorem localBudget_range (P T : ℕ) :
    Lattice.RangeBound (inputs c.Λ) (c.localBudget P T) (2*(T+radius P)) :=
  c.field_range (c.localBudget_uses _ _) (c.localBudget_measurable _ _)

theorem localBudget_tail (P T : ℕ) (z : Point) {u : ℝ} (hu : 0 < u) :
    (inputs c.Λ).real {ω | u ≤ c.localBudget P T z ω} ≤ budgetBound P T/u^32 := by
  have hN : (Lattice.ball z T).Nonempty := Finset.card_pos.mp (by rw [ball_size]; positivity)
  have ht := sum_scale_tail (F := c.light P) _ hN (mul_pos (show (0:ℝ) < 2 by norm_num) (joinBound_pos P))
    hu (fun i _ _ hv => c.light_tail P i hv)
  rw [ball_size] at ht
  exact ht

end Setup

end
end KPZ.Junction
