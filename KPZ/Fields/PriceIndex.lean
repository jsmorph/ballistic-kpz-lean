module

public import KPZ.Fields.Envelope
public import KPZ.Fields.RoadComparison

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Separation Real

variable {α : ℝ} {a : PriceScales} {i j : ℕ}

theorem amplitude_upper (hα : α ≤ 1/2) (i : ℕ) :
    amplitude α i ≤ speed * √((2:ℝ)^i) := by
  have h (k : ℕ) : beta (2^k) ≤ speed * √((2:ℝ)^k) := by
    simpa using beta_upper (one_le_pow₀ (by norm_num : (1:ℝ≥0) ≤ 2) (n := k))
  induction i with
  | zero => simpa [amplitude] using h 0
  | succ i ih =>
    rw [amplitude]
    apply max_le _ (h _)
    have hs := speed_pos
    apply (mul_le_mul (rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) hα) ih (amplitude_pos _ _).le (by positivity)).trans_eq
    rw [← sqrt_eq_rpow,pow_succ',sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring

theorem price_limit (hα : α ≤ 1/2) : Tendsto (price α) atTop (𝓝 0) := by
  have h := tendsto_sqrt_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  apply squeeze_zero (fun i => (price_pos α i).le) _ (h.const_div_atTop speed)
  intro i
  change amplitude α i / 2^i ≤ speed / √((2:ℝ)^i)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right (amplitude_upper hα i) (sqrt_nonneg _)).trans_eq
  rw [mul_assoc,mul_self_sqrt (by positivity)]

theorem rate_limit (a : PriceScales) : Tendsto a.rate atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one a.factor.le a.small).mul_const (a.rate 0)
  rw [zero_mul] at h
  exact h.congr fun i => by simpa using (rate_shift a 0 i).symm

theorem rate_anti (a : PriceScales) : Antitone a.rate := by
  apply antitone_nat_of_succ_le
  intro i
  rw [a.rate_succ]
  exact mul_le_of_le_one_left (a.rate_pos _).le a.small.le

theorem exists_index (a : PriceScales) (α : ℝ) (i : ℕ) : ∃ k, a.rate k ≤ price α i :=
  ((rate_limit a).eventually_le_const (price_pos _ _)).exists

open scoped Classical in
def index (a : PriceScales) (α : ℝ) (i : ℕ) := Nat.find (exists_index a α i)

theorem index_upper (a : PriceScales) (α : ℝ) (i : ℕ) :
    a.rate (index a α i) ≤ price α i := by
  classical
  exact Nat.find_spec (exists_index a α i)

theorem index_le {k : ℕ} (h : a.rate k ≤ price α i) : index a α i ≤ k := by
  classical
  exact Nat.find_min' (exists_index a α i) h

theorem index_lower (h : price α i ≤ a.rate 0) :
    a.f * price α i ≤ a.rate (index a α i) := by
  cases he : index a α i with
  | zero => exact (mul_le_of_le_one_left (price_pos _ _).le a.small.le).trans h
  | succ k =>
    rw [a.rate_succ]
    have hh : price α i ≤ a.rate k := le_of_not_gt fun hl =>
      (show ¬ index a α i ≤ k by omega) (index_le hl.le)
    exact mul_le_mul_of_nonneg_left hh a.factor.le

theorem index_mono (a : PriceScales) (hα : α ≤ 1) : Monotone (index a α) :=
  fun _ _ hij => index_le ((index_upper _ _ _).trans (price_anti hα hij))

theorem index_limit (a : PriceScales) (hα : α ≤ 1/2) : Tendsto (index a α) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [(price_limit hα).eventually_lt_const (a.rate_pos k)] with i hi
  exact le_of_not_gt fun h => hi.not_ge ((rate_anti a h.le).trans (index_upper _ _ _))

def penalty (i : ℕ) := ((2:ℕ)^100)^i

theorem penalty_limit : Tendsto penalty atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ (by norm_num : (1:ℕ) < 2) (by decide))

theorem price_floor (α : ℝ) (h : j ≤ i+i) : (1/4:ℝ)^i ≤ price α j := by
  rw [one_div,inv_pow,price,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (amplitude_one α j))
  rw [show (4:ℝ)=2*2 by norm_num,mul_pow,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

end Contact

end
end KPZ.Fields
