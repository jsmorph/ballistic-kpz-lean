module

public import KPZ.Series
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace KPZ.EndpointMoments

open MeasureTheory Filter Real
noncomputable section

variable {c C : ℝ}

theorem exponential_of_tail (hc : 0 < c) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
      ∀ u z : ℝ, 0 < u → 0 < z → 4*z*u ≤ c →
      ∀ X : Ω → ℝ, Measurable X → Integrable (fun ω => exp (z*X ω)) μ →
      (∀ k : ℝ, 1 ≤ k → μ.real {ω | k*u < X ω} ≤ C*exp (-c*k)) →
      (∫ ω, exp (z*X ω) ∂μ) ≤ M := by
  let b (j : ℕ) := (1+C)*exp (c/2)*exp (-(c/2))^j
  have hs : Summable b := (summable_geometric_of_lt_one
    (exp_pos (-(c/2))).le (exp_lt_one_iff.mpr (by linarith))).mul_left _
  refine ⟨_,hs.tsum_pos (fun _ => by unfold b; positivity) 0 (by unfold b; positivity),?_⟩
  intro Ω _ μ _ u z hu hz hz' X hm hi ht
  let E (j : ℕ) := {ω | j = 0 ∨ (j:ℝ)*u < X ω}
  have he (j : ℕ) : MeasurableSet (E j) :=
    (MeasurableSet.const _).union (measurableSet_lt measurable_const hm)
  have hp (j : ℕ) : μ.real (E j) ≤ (1+C)*exp (-c*j) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · simp [E,hC.le]
    have heq : E j = {ω | (j:ℝ)*u < X ω} := by simp [E,hj.ne']
    rw [heq]
    exact (ht _ (by exact_mod_cast hj)).trans (mul_le_mul_of_nonneg_right
      (by linarith) (exp_pos _).le)
  let f (j : ℕ) := (E j).indicator fun _ => exp (c/2*(j+1))
  apply integral_le_series (g := f) hi (fun _ => (exp_pos _).le)
    (fun j => (integrable_const _).indicator (he j))
    (fun j => Set.indicator_nonneg fun _ _ => (exp_pos _).le) hs
  · intro j
    dsimp only [f]
    rw [integral_indicator (he j),setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hp j) (exp_pos _).le).trans_eq ?_
    dsimp only [b]
    rw [← exp_nat_mul,mul_assoc,mul_assoc,← exp_add,← exp_add]
    congr 2
    ring
  filter_upwards with ω
  let j := ⌊X ω/(2*u)⌋₊
  have hj : X ω < ((j:ℝ)+1)*(2*u) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hω : ω ∈ E j := by
    rcases Nat.eq_zero_or_pos j with he|he
    · exact Or.inl he
    have hx : 0 ≤ X ω/(2*u) := by
      by_contra! h
      exact he.ne' (Nat.floor_of_nonpos h.le)
    have hj' : (j:ℝ)*(2*u) ≤ X ω := (le_div_iff₀ (by positivity)).mp (Nat.floor_le hx)
    exact Or.inr (by nlinarith only [hj',mul_pos (Nat.cast_pos.mpr he : 0 < (j:ℝ)) hu])
  refine ⟨j,?_⟩
  dsimp only [f]
  rw [Set.indicator_of_mem hω,exp_le_exp]
  linarith only [mul_lt_mul_of_pos_left hj hz,
    mul_le_mul_of_nonneg_right hz' (show 0 ≤ (j:ℝ)+1 by positivity)]

end

end KPZ.EndpointMoments
