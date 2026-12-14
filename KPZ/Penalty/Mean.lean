module

public import KPZ.Penalty.Symmetry

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def mean (Λ n : ℕ) (y : ℤ) := ∫ z, gain Λ z 0 y ∂law Λ n

variable {Λ m n : ℕ} {x y : ℤ}

theorem mean_translate (Λ n : ℕ) (x y : ℤ) :
    (∫ z, gain Λ z x (x+y) ∂law Λ n) = mean Λ n y := by
  simpa only [mean,gain_translate,zero_add,add_comm y x] using
    integral_preserving (reindex_law Λ n (Equiv.addRight x)) (measurable_gain Λ n 0 y)

theorem mean_even (Λ n : ℕ) (x : ℤ) : mean Λ n (-x) = mean Λ n x := by
  simpa only [mean,gain_flip,neg_zero] using
    integral_preserving (reindex_law Λ n (Equiv.neg ℤ)) (measurable_gain Λ n 0 x)

@[simp] theorem mean_zero (Λ : ℕ) (x : ℤ) : mean Λ 0 x = 0 := by simp [mean]

theorem mean_lower (Λ n : ℕ) (x : ℤ) : -(Λ:ℝ)*x.natAbs ≤ mean Λ n x := by
  simpa [mean] using integral_mono (integrable_const (μ := law Λ n) (-(Λ:ℝ)*(x-0).natAbs))
    (gain_integrable Λ 0 x (law Λ n)) (fun z => gain_lower Λ z 0 x)

theorem mean_bounds (Λ n : ℕ) (x : ℤ) : -(Λ:ℝ)*n ≤ mean Λ n x ∧ mean Λ n x ≤ n := by
  have hi := gain_integrable Λ 0 x (law Λ n)
  constructor
  · simpa [mean] using integral_mono (integrable_const (-(Λ:ℝ)*n)) hi
      (fun z => (gain_bounds Λ z 0 x).1)
  · simpa [mean] using integral_mono hi (integrable_const (n:ℝ))
      (fun z => (gain_bounds Λ z 0 x).2)

theorem mean_append (Λ : ℕ) (hx : x.natAbs ≤ m) (hy : y.natAbs ≤ n) :
    mean Λ m x + mean Λ n y ≤ mean Λ (m+n) (x+y) := by
  have h₁ := measurePreserving_fst (μ := law Λ m) (ν := law Λ n)
  have h₂ := measurePreserving_snd (μ := law Λ m) (ν := law Λ n)
  have h₃ := append_law Λ m n
  have ha := h₁.integrable_comp_of_integrable (gain_integrable Λ 0 x (law Λ m))
  have hb := h₂.integrable_comp_of_integrable (gain_integrable Λ x (x+y) (law Λ n))
  have hc := h₃.integrable_comp_of_integrable (gain_integrable Λ 0 (x+y) (law Λ (m+n)))
  simp only [Function.comp_def] at ha hb hc
  rw [← mean_translate Λ n x y,mean,mean,
    ← integral_preserving h₁ (measurable_gain Λ m 0 x),
    ← integral_preserving h₂ (measurable_gain Λ n x (x+y)),
    ← integral_preserving h₃ (measurable_gain Λ (m+n) 0 (x+y)),← integral_add ha hb]
  apply integral_mono (ha.add hb) hc
  intro p
  exact gain_append Λ p.1 p.2 (by rwa [sub_zero]) (by rwa [add_sub_cancel_left])

def shiftedMean (Λ n : ℕ) (x : ℤ) := mean Λ n x + (Λ:ℝ)*n

theorem shifted_bounds (Λ n : ℕ) (x : ℤ) :
    0 ≤ shiftedMean Λ n x ∧ shiftedMean Λ n x ≤ (1+(Λ:ℝ))*n := by
  unfold shiftedMean
  constructor <;> linarith [mean_bounds Λ n x]

theorem shifted_append (Λ : ℕ) (hx : x.natAbs ≤ m) (hy : y.natAbs ≤ n) :
    shiftedMean Λ m x + shiftedMean Λ n y ≤ shiftedMean Λ (m+n) (x+y) := by
  simp only [shiftedMean,Nat.cast_add]
  linarith [mean_append Λ hx hy]

theorem shifted_mono (Λ : ℕ) (hx : x.natAbs ≤ m) (h : m + (y-x).natAbs ≤ n) :
    shiftedMean Λ m x ≤ shiftedMean Λ n y := by
  have hp := shifted_append Λ hx (show (y-x).natAbs ≤ n-m by omega)
  rw [Nat.add_sub_of_le (by omega : m ≤ n),add_sub_cancel] at hp
  exact le_trans (le_add_of_nonneg_right (shifted_bounds _ _ _).1) hp

theorem shifted_repeat (Λ : ℕ) (hx : x.natAbs ≤ m) (k : ℕ) :
    (k:ℝ) * shiftedMean Λ m x ≤ shiftedMean Λ (k*m) (k*x) := by
  induction k with
  | zero => simp [shiftedMean]
  | succ k ih =>
    have hh : ((k:ℤ)*x).natAbs ≤ k*m := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ hx
    rw [Nat.succ_mul,Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact (add_le_add ih le_rfl).trans (shifted_append Λ hh hx)

end
end KPZ.Penalty
