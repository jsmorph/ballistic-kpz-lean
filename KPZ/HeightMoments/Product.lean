module

public import KPZ.HeightMoments.Square

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Barrier Real

variable {k m n : ℕ} {z w : ℝ}

def integerMGF (n : ℕ) (z : ℝ) := ∫ ω, exp (z*integerCost ω) ∂grid 1 n

theorem exp_integrable (n : ℕ) (hz : 0 ≤ z) :
    Integrable (fun ω => exp (z*integerCost ω)) (grid 1 n) := by
  apply (integrable_const (exp (z*(speed*n)))).mono' (by fun_prop)
  filter_upwards with ω
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_monotone (mul_le_mul_of_nonneg_left (integer_bounds ω).2 hz)

theorem integerMGF_nonneg (n : ℕ) (z : ℝ) : 0 ≤ integerMGF n z :=
  integral_nonneg fun _ => (exp_pos _).le

theorem integerMGF_le (n : ℕ) (hz : 0 ≤ z) :
    integerMGF n z ≤ exp (z*(speed*n)) := by
  refine le_trans (integral_mono (exp_integrable n hz)
    (integrable_const (exp (z*(speed*n)))) ?_) (by simp)
  intro ω
  exact exp_monotone (mul_le_mul_of_nonneg_left (integer_bounds ω).2 hz)

theorem integerMGF_mono (n : ℕ) (hz : 0 ≤ z) (h : z ≤ w) :
    integerMGF n z ≤ integerMGF n w :=
  integral_mono (exp_integrable n hz) (exp_integrable n (hz.trans h)) fun ω =>
    exp_monotone (mul_le_mul_of_nonneg_right h (integer_bounds ω).1)

theorem integerMGF_add (m n : ℕ) (hz : 0 ≤ z) :
    integerMGF (m+n) z ≤ integerMGF m z * integerMGF n z := by
  have hp := append_grid 1 m n
  have h (n : ℕ) := exp_integrable n hz
  unfold integerMGF
  rw [← integral_preserving hp (show Measurable (fun ω : Sample (m+n) => exp (z*integerCost ω)) by fun_prop),← integral_prod_mul]
  apply integral_mono_ae (hp.integrable_comp_of_integrable (h _)) ((h m).mul_prod (h n))
  filter_upwards [(measurePreserving_fst (ν := grid 1 n)).quasiMeasurePreserving.ae
    (coherent_ae 1 m),(measurePreserving_snd (μ := grid 1 m)).quasiMeasurePreserving.ae
      (coherent_ae 1 n)] with p hω hν
  simp only [Function.comp_apply,← exp_add,← mul_add]
  exact exp_monotone (mul_le_mul_of_nonneg_left (append_bound hω hν) hz)

theorem integerMGF_mul (k n : ℕ) (hz : 0 ≤ z) :
    integerMGF (k*n) z ≤ (integerMGF n z)^k := by
  induction k with
  | zero => simpa using integerMGF_le 0 hz
  | succ i ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (integerMGF_add _ _ hz).trans (mul_le_mul_of_nonneg_right ih (integerMGF_nonneg _ _))

theorem integerMGF_split (hk : 2 ≤ k) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h : integerMGF (n/k) z ≤ 2) :
    integerMGF n z ≤ exp (speed*k)*2^k := by
  have he := (integerMGF_add (n%k) (k*(n/k)) hz)
  rw [Nat.mod_add_div] at he
  refine he.trans (mul_le_mul ((integerMGF_le _ hz).trans ?_)
    ((integerMGF_mul k (n/k) hz).trans (pow_le_pow_left₀
      (integerMGF_nonneg _ _) h k)) (integerMGF_nonneg _ _) (exp_pos _).le)
  apply exp_monotone
  have hv := speed_pos
  exact (mul_le_of_le_one_left (by positivity) hz').trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt n (by omega : 0 < k)).le) hv.le)

end
end KPZ.HeightMoments
