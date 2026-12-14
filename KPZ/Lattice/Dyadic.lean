module

public import KPZ.Lattice.Loss
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → Ω → ℝ} {A V ε : ℝ}

def cutoff (k : ℕ) := 2^k-1

theorem cutoff_succ (k : ℕ) : cutoff k + 1 = 2^k :=
  Nat.sub_add_cancel (Nat.one_le_two_pow)

theorem cutoff_real (k : ℕ) : (cutoff k:ℝ) + 1 = 2^k := by
  exact_mod_cast cutoff_succ k

theorem dyadic_deviations (hf : ∀ n, MemLp (F n) 2 μ)
    (hv : ∀ n, Var[F n; μ] ≤ (n+1)*V) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, |F (cutoff k) ω - ∫ x, F (cutoff k) x ∂μ| < ε * 2^k := by
  let E (k : ℕ) := {ω | ε * 2^k ≤ |F (cutoff k) ω - ∫ x, F (cutoff k) x ∂μ|}
  have h (k : ℕ) : μ (E k) ≤ ENNReal.ofReal ((V/ε^2)*(1/2:ℝ)^k) := by
    apply (meas_ge_le_variance_div_sq (hf (cutoff k)) (by positivity : 0 < ε*2^k)).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right (hv (cutoff k)) (sq_nonneg _)).trans
    rw [cutoff_real,div_pow]
    exact le_of_eq (by field_simp; ring)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (V/ε^2)
  have hu : ∑' k, μ (E k) ≠ ⊤ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum h)
  simpa only [E,Set.mem_ofPred_eq,not_le] using ae_eventually_notMem hu

theorem eventual_upper (hf : ∀ n, MemLp (F n) 2 μ)
    (hv : ∀ n, Var[F n; μ] ≤ (n+1)*V) (ha : 0 ≤ A)
    (hm : ∀ n, ∫ x, F n x ∂μ ≤ A*(n+1)) (h : ∀ ω, Monotone fun n => F n ω)
    (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, F n ω ≤ (2*A+ε)*(n+1) := by
  filter_upwards [dyadic_deviations hf hv (half_pos hε)] with ω hω
  obtain ⟨K,hK⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop (2^K:ℕ)] with n hn
  let k := Nat.log 2 (n+1)
  have hu : K ≤ k := Nat.le_log_of_pow_le (by decide) (hn.trans (by omega))
  have h₁ : n ≤ cutoff (k+1) := by
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
    unfold cutoff k
    omega
  have h₂ : (2:ℝ)^k ≤ n+1 := by exact_mod_cast (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  have he := (abs_lt.mp (hK (k+1) (by omega))).2
  have h₃ := hm (cutoff (k+1))
  rw [cutoff_real] at h₃
  rw [pow_succ] at h₃ he
  apply (h ω h₁).trans
  linarith only [he,h₃,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*A+ε)]

end
end KPZ.Lattice
