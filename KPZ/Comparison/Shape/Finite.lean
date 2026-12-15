module

public import KPZ.Comparison.Shape.Outer

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}

theorem finite_union {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) (P : ι → Ω → Prop)
    (hh : ∀ i ∈ s, Except μ C (P i)) :
    Except μ (s.card*C) (fun ω => ∀ i ∈ s, P i ω) := by
  let F (i : ι) := {ω | ¬P i ω}
  apply le_trans _ ((measureReal_biUnion_finset_le (μ := μ) s F).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw
    by_contra he
    apply hw
    intro i hi
    by_contra hh'
    exact he (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hh'⟩⟩)
  apply le_trans (Finset.sum_le_sum (f := fun i => μ.real (F i)) (g := fun _ => C) hh)
  rw [Finset.sum_const,nsmul_eq_mul]

def rangeBox (M : ℝ) (t : ℝ≥0) := window 0 ⌊M*t⌋₊

theorem range_mem (hx : |(i:ℝ)| ≤ M*t) : i ∈ rangeBox M t := by
  rw [rangeBox,mem_window,sub_zero]
  exact Nat.le_floor (by rwa [cast_abs_int])

theorem range_size (ht : 1 ≤ t) (hM : 0 ≤ M) :
    ((rangeBox M t).card:ℝ) ≤ (2*M+1)*t := by
  rw [rangeBox,window_card]
  push_cast
  linarith [Nat.floor_le (mul_nonneg hM t.coe_nonneg),show (1:ℝ) ≤ t by exact_mod_cast ht]

theorem origin_cell (hi : i ∈ cell (cellSize t) 0) : |(i:ℝ)| ≤ t := by
  rw [abs_of_nonneg (cellSize_mem hi).1]
  exact (cellSize_mem hi).2.le.trans (spatialWidth_le t)

theorem outer_union {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (ho : ∀ t : ℝ≥0, 0 < t → ∀ i j, Except (clocks t) (exp (-c*t)) (Outer q ε t i j))
    (ht : 1 ≤ t) (hr : r ≤ c/2*t) :
    Except (clocks t) ((2*M+1)^2*(8/c^2)*exp (-r))
      (fun ω => ∀ i ∈ rangeBox M t, ∀ j ∈ rangeBox M t, Outer q ε t i j ω) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hi (i : ℤ) := finite_union (rangeBox M t) (Outer q ε t i) (fun j _ => ho t ht₀ i j)
  have hu := finite_union (rangeBox M t)
    (fun i ω => ∀ j ∈ rangeBox M t, Outer q ε t i j ω) (fun i _ => hi i)
  apply hu.mono
  have h₁ := pow_le_pow_left₀ (by positivity) (range_size ht hM.le) 2
  have h₂ := pow_div_factorial_le_exp (c/2*t) (by positivity) 2
  norm_num [Nat.factorial] at h₂
  have h₃ : (t:ℝ)^2 ≤ 8/c^2*exp (c/2*t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h₂]
  have h₄ : exp (c/2*t)*exp (-c*t) ≤ exp (-r) := by rw [← exp_add,exp_le_exp]; linarith
  rw [← mul_assoc,← sq]
  apply (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans
  rw [mul_pow,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le) (sq_nonneg (2*M+1)))
  rw [mul_assoc (8/c^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ (by positivity)) (sq_nonneg _)

theorem raw_union (ht : 1 ≤ t) (r : ℝ) :
    Except (clocks t) (9*exp 1*exp (-r))
      (fun ω => ∀ i ∈ cell (cellSize t) 0, Raw false i (maxSpeed*t+r) ω) := by
  have h := finite_union (rangeBox 1 t) (fun i => Raw false i (3*exp 1*t+(t+r)))
    (μ := clocks t) (fun i _ => raw false i (t+r) t)
  have hi : ((rangeBox 1 t).card:ℝ) * (3*exp 1*exp (-(t+r))) ≤ 9*exp 1*exp (-r) := by
    rw [neg_add,exp_add,exp_neg (t:ℝ)]
    have h₁ : ((rangeBox 1 t).card:ℝ) ≤ 3*exp t := by
      linarith [range_size ht (M := 1) zero_le_one,add_one_le_exp t]
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    field_simp
    exact le_of_eq (by ring)
  apply (h.mono hi).imp
  intro ω hw i hi
  rw [show maxSpeed*t+r = 3*exp 1*t+(t+r) by unfold maxSpeed; ring]
  exact hw i (range_mem (by simpa using origin_cell hi))

end
end KPZ.Comparison.Shape
