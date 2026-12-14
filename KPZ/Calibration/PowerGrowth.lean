module

public import KPZ.Calibration.RegularWidth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

theorem beta_growth_of_doubling {D : ℝ≥0} (hD : 1 < D)
    (h : ∀ t : ℝ≥0, 1 ≤ t → 2 * beta t ≤ beta (D*t)) : BetaGrowth := by
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  have hD₀ := zero_lt_one.trans hD'
  let η := log 2 / log D
  have hη : 0 < η := div_pos (log_pos (by norm_num)) (log_pos hD')
  have he (k : ℕ) : ((D : ℝ)^k)^η = 2^k := by
    have he' : (D : ℝ)^η = 2 := by
      rw [rpow_def_of_pos hD₀,show log D * η = log 2 from
        mul_div_cancel₀ _ (log_pos hD').ne',exp_log (by norm_num)]
    rw [← rpow_natCast_mul hD₀.le,mul_comm,rpow_mul_natCast hD₀.le,he']
  refine ⟨1/2,η,by norm_num,hη,?_⟩
  intro s t hs hst
  have hs' := zero_lt_one.trans_le hs
  have hs₀ := NNReal.coe_pos.mpr hs'
  have hβ (k : ℕ) : 2^k * beta s ≤ beta (D^k*s) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
        (h _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD.le) hs))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hs').mpr hst) hD
  have hh := (hβ k).trans (beta_mono (by positivity) ((le_div_iff₀ hs').mp hk))
  have hk'' : (t : ℝ)/s ≤ (D : ℝ)^(k+1) := by exact_mod_cast hk'.le
  apply le_trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hk'' hη.le) (by norm_num : (0 : ℝ) ≤ 1/2))
  rw [he,pow_succ,le_div_iff₀ (beta_pos _)]
  linarith

theorem beta_growth_of_grid {B s : ℝ≥0} (hB : 1 < B) (hs : 1 ≤ s) (m : ℕ)
    (h : ∀ k : ℕ, 2 * beta (B^k*s) ≤ beta (B^(k+m)*s)) : BetaGrowth := by
  have hB' := zero_lt_one.trans hB
  have hs' := zero_lt_one.trans_le hs
  have hB₁ := one_lt_pow₀ hB (Nat.succ_ne_zero m)
  apply beta_growth_of_doubling (hB₁.trans_le (le_mul_of_one_le_right (by positivity) hs))
  intro t ht
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ht hB
  have hl := hk'.le.trans (le_mul_of_one_le_right (by positivity) hs)
  apply le_trans (mul_le_mul_of_nonneg_left
    (beta_mono (zero_lt_one.trans_le ht) hl) (by norm_num))
  apply le_trans (h (k+1))
  apply beta_mono (by positivity)
  rw [show k+1+m=m+1+k by omega,pow_add]
  calc
    _ = B^(m+1)*s*B^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

theorem beta_growth_of_comparison {B : ℝ≥0} (hB : 1 < B) (σ : ℝ≥0 → ℝ) {C ε : ℝ}
    (hε : 0 < ε) (h : ∀ᶠ t in atTop, 0 < σ t ∧ σ t ≤ C * beta t ∧
      2*σ t ≤ σ (B*t) ∧ (2*beta t ≤ beta (B*t) → ε*beta t ≤ σ t)) :
    BetaGrowth := by
  obtain ⟨s,h'⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have hs₀ := (h' s le_rfl).2
  have hs' := zero_lt_one.trans_le hs₀
  have hB₀ := NNReal.coe_pos.mpr (zero_lt_one.trans hB)
  let t (k : ℕ) := B^k*s
  have ht (k) : s ≤ t k := le_mul_of_one_le_left hs'.le (one_le_pow₀ hB.le)
  have hh (k) := (h' (t k) (ht k)).1
  have hnext (k) : t (k+1) = B*t k := by unfold t; rw [pow_succ',mul_assoc]
  let c := min (σ s / beta s) (ε / B)
  have hc : 0 < c := lt_min (div_pos (h' s le_rfl).1.1 (beta_pos s)) (div_pos hε hB₀)
  have hl (k : ℕ) : c * beta (t k) ≤ σ (t k) := by
    induction k with
    | zero =>
      rw [show t 0 = s by simp [t]]
      exact (le_div_iff₀ (beta_pos s)).mp (min_le_left _ _)
    | succ k ih =>
      rw [hnext]
      rcases le_total (2*beta (t k)) (beta (B*t k)) with h₁|h₁
      · have hk := hs'.trans_le (ht k)
        have hb := beta_ratio hk (le_mul_of_one_le_left hk.le hB.le)
        have hb' := beta_pos (B*t k)
        rw [NNReal.coe_mul B (t k),div_le_div_iff₀ (by positivity) hb',
          ← mul_assoc (beta (t k)),mul_comm (t k : ℝ)] at hb
        have hb₁ := le_of_mul_le_mul_right hb (NNReal.coe_pos.mpr hk)
        calc
          _ ≤ c * (beta (t k) * B) := mul_le_mul_of_nonneg_left hb₁ hc.le
          _ = c * B * beta (t k) := by ring
          _ ≤ ε * beta (t k) := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ hB₀).mp (min_le_right _ _)) (beta_pos _).le
          _ ≤ σ (t k) := (hh k).2.2.2 h₁
          _ ≤ σ (B*t k) := by linarith [(hh k).1,(hh k).2.2.1]
      · exact (mul_le_mul_of_nonneg_left h₁ hc.le).trans
          (by linarith [(hh k).2.2.1])
  have hu (k m : ℕ) : 2^m * σ (t k) ≤ σ (t (k+m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc,hnext,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hh _).2.2.1
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*C/c) (by norm_num : (1 : ℝ) < 2)
  have hC := pos_of_mul_pos_left ((hh 0).1.trans_le (hh 0).2.1) (beta_pos _).le
  apply beta_growth_of_grid hB hs₀ m
  intro k
  apply le_of_mul_le_mul_left _ hC
  calc
    _ ≤ (2^m*c) * beta (t k) := by
      rw [← mul_assoc,mul_comm C]
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hm).le (beta_pos _).le
    _ ≤ 2^m * σ (t k) := by rw [mul_assoc]; gcongr; exact hl k
    _ ≤ σ (t (k+m)) := hu k m
    _ ≤ C * beta (t (k+m)) := (hh _).2.1

end Calibration

end
end KPZ
