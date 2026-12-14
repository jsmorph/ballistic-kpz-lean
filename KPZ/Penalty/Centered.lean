module

public import KPZ.Penalty.Potential

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def potentialMean (Λ : ℕ) (a : Point) := ∫ z, potential Λ a z ∂world Λ

variable {Λ : ℕ}

@[simp] theorem potentialMean_zero (Λ : ℕ) : potentialMean Λ 0 = 0 := by simp [potentialMean]

theorem potentialMean_add (Λ : ℕ) (a b : Point) :
    potentialMean Λ (a+b) = potentialMean Λ a + potentialMean Λ b := by
  have h := integral_preserving (translate_law Λ b) (measurable_potential Λ a)
  rw [integral_congr_ae (potential_translate Λ a b),integral_sub (integrable_potential _ _)
    (integrable_potential _ _)] at h
  exact sub_eq_iff_eq_add.mp h

theorem potentialMean_reflect (Λ : ℕ) (a : Point) :
    potentialMean Λ (mirror a) = potentialMean Λ a := by
  have h := integral_preserving (reflect_law Λ) (measurable_potential Λ a)
  rw [integral_congr_ae (potential_reflect Λ a)] at h
  exact h

theorem potentialMean_nonneg (Λ : ℕ) (d : Move) : 0 ≤ potentialMean Λ (advance 0 d) :=
  (difference_step_bounded Λ 0 d).integral_nonneg (difference_upper Λ 0 d)
    (integral_difference Λ 0 _)

theorem potentialMean_layers (Λ n : ℕ) :
    potentialMean Λ (n,0) = n * potentialMean Λ (1,0) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,zero_mul,show ((0,0):Point) = 0 by rfl,potentialMean_zero]
  | succ n ih =>
    rw [show ((↑(n+1):ℤ),0) = ((n,0):Point)+(1,0) by simp,
      potentialMean_add,ih,Nat.cast_succ,add_mul,one_mul]

theorem potentialMean_bound (hΛ : 0 < Λ) (n : ℕ) :
    n * potentialMean Λ (1,0) ≤ v Λ * (tau Λ:ℝ) * n - mean Λ n 0 := by
  have hw := world_window Λ 0 n
  have hi := hw.integrable_comp_of_integrable (gain_integrable Λ 0 0 _)
  have hp := potential_gain hΛ (n := n) 0 (y := 0) (by simp)
  simp only [Prod.fst_zero,Prod.snd_zero,zero_add,potential_zero,sub_zero] at hp
  simp only [Function.comp_def] at hi
  rw [← potentialMean_layers,potentialMean,mean,← integral_preserving hw (measurable_gain _ _ _ _)]
  apply le_trans (integral_mono_ae (integrable_potential _ _) ((integrable_const _).sub hi) hp)
  simp only [Pi.sub_apply,integral_sub (integrable_const _) hi]
  simp

theorem potentialMean_vertical (hΛ : 0 < Λ) : potentialMean Λ (1,0) = 0 := by
  have ht := tau_real_pos hΛ
  have hl := shape_limit hΛ (n := 1) (x := 0) (by decide) (by decide)
  simp only [Nat.mul_one,mul_zero,Int.cast_zero,zero_div,← show v Λ = shape Λ 0 from rfl] at hl
  have hc := (hl.mul_const (tau Λ:ℝ)).const_sub (v Λ * (tau Λ:ℝ))
  rw [sub_self] at hc
  refine le_antisymm (ge_of_tendsto hc ?_) (potentialMean_nonneg Λ .stay)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ ht.ne',le_sub_iff_add_le,add_comm,
    ← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith [potentialMean_bound hΛ n]

theorem potentialMean_eq_zero (hΛ : 0 < Λ) (a : Point) : potentialMean Λ a = 0 := by
  have h (j : ℤ) : potentialMean Λ (j,0) = 0 := by
    rcases Int.eq_nat_or_neg j with ⟨n,rfl|rfl⟩
    · rw [potentialMean_layers,potentialMean_vertical hΛ,mul_zero]
    have he := potentialMean_add Λ (-(n:ℤ),0) (n,0)
    rw [show ((-(n:ℤ),0):Point)+((n:ℤ),0) = 0 by ext <;> simp,potentialMean_zero,
      potentialMean_layers,potentialMean_vertical hΛ,mul_zero,add_zero] at he
    exact he.symm
  have he := potentialMean_add Λ a (mirror a)
  rw [show a+mirror a = (a.1+a.1,0) by ext <;> simp [mirror],h,potentialMean_reflect] at he
  linarith

theorem integral_potential (hΛ : 0 < Λ) (a : Point) :
    (∫ z, potential Λ a z ∂world Λ) = 0 := potentialMean_eq_zero hΛ a

end
end KPZ.Penalty
