module

public import KPZ.Calibration.CellSum
public import KPZ.Calibration.Crossing
public import KPZ.Calibration.Identification

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

variable {m : ℝ≥0 → ℕ} {z : ℝ}

private theorem local_estimates (hg : BetaGrowth) (hx : Crossing m) (hz : 0 < z) :
    ∃ K P : ℝ, 0 < K ∧ 0 < P ∧ ∀ᶠ n in atTop, 0 < m n ∧ ∀ N : ℝ≥0, 1 ≤ N →
      cellMGF (m n) (z/beta n) (N*n) ≤ K * centeredMGF (z/beta n) ((N+1)*n) ∧
      cellMGF (m n) (2*z/beta n) (N*n) ≤ K * exp (P*(N+1)) ∧
      exp (-(P*(N+1))) ≤ centeredMGF (z/beta n) ((N+1)*n) := by
  have hz' : 0 ≤ 2*z := by positivity
  obtain ⟨A,hA,h₁⟩ := hx.bound hz.le
  obtain ⟨B,hB,h₂⟩ := hx.bound hz'
  obtain ⟨L,hL,h₃⟩ := hx.lower hz
  obtain ⟨Q,h₄⟩ := hg.bounded_pressure hz'
  let P := max L Q
  have hP := hL.trans_le (le_max_left L Q)
  refine ⟨max A B,P,hA.trans_le (le_max_left _ _),hP,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
  refine ⟨h1.1,?_⟩
  intro N hN
  have ht : 0 < N+1 := by positivity
  have he : (N+1)*n = n + N*n := by ring
  have hq := div_nonneg hz.le (beta_pos n).le
  have hq' := div_nonneg hz' (beta_pos n).le
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact (h1.2 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (centeredMGF_pos hq _).le)
  · have h := h2.2 (N*n)
    rw [← he] at h
    apply h.trans
    apply mul_le_mul (le_max_right _ _) _ (centeredMGF_pos hq' _).le (hB.le.trans (le_max_right _ _))
    apply le_trans (centeredMGF_le hq' (mul_pos ht hn))
    apply exp_monotone
    rw [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,mul_comm,mul_assoc,mul_comm P]
    exact mul_le_mul_of_nonneg_left (h4.trans (le_max_right L Q)) (by positivity)
  · have h := h3 (N+1) (by simp)
    rw [NNReal.coe_add,NNReal.coe_one] at h
    exact le_trans (exp_monotone (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_max_left L Q) (by positivity)))) h

private theorem absorb_tail {X T H P K C a Y : ℝ}
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hx : 4*P*T ≤ a*X) (hu : H ≤ K*exp (P*T)) (hl : exp (-(P*T)) ≤ Y) :
    exp (-(a*X)) * (1 + C + H) ≤ exp (-(a/2*X)) * ((1+C+K)*Y) := by
  calc
    _ ≤ exp (-(a*X)) * ((1+C+K) * exp (P*T)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))) hu
    _ = (1+C+K) * exp (-(a*X) + P*T) := by rw [exp_add]; ring
    _ ≤ (1+C+K) * exp (-(a/2*X) + -(P*T)) :=
      mul_le_mul_of_nonneg_left (exp_monotone (by linarith)) (by positivity)
    _ = exp (-(a/2*X)) * ((1+C+K) * exp (-(P*T))) := by rw [exp_add]; ring
    _ ≤ _ := by gcongr

theorem pressure_comparison (hg : BetaGrowth) (hx : Crossing m)
    (hr : RangeControl m) (hz : 0 < z) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ N : ℝ≥0, 1 ≤ N →
      N * normalizedPressure z n ≤ log (B * (N+1)) + slabLogMGF z (N+1) n := by
  obtain ⟨K,P,hK,hP,he⟩ := local_estimates hg hx hz
  obtain ⟨a,C,ha,hC,hf⟩ := hr.far hz
  have hc := zero_lt_one.trans_le hC
  let D := max (4*C) (4*P/a)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨L,hL,hS⟩ := cell_pressure_sum (by positivity : 0 < a/2) hD.le
  refine ⟨L*(1+C+K),by positivity,?_⟩
  filter_upwards [he,hf,eventually_gt_atTop 0] with n hn hfar hn'
  intro N hN
  have hnN : 0 < N := zero_lt_one.trans_le hN
  let Y := centeredMGF (z/beta n) ((N+1)*n)
  have hq := (div_pos hz (beta_pos n)).le
  have hY : 0 < Y := centeredMGF_pos hq _
  have h : (N : ℝ) * normalizedPressure z n = ((N*n : ℝ≥0) : ℝ) * pressure (z/beta n) := by
    rw [normalizedPressure,NNReal.coe_mul,mul_assoc]
  have h1 : (1 : ℝ) ≤ N+1 := by simp
  obtain ⟨hnear,hu,hl⟩ := hn.2 N hN
  have hsmall (j : ℤ) : CellBound (m n) (z/beta n) (N*n) j ((1+C+K)*Y) := by
    apply (cell_bound hn.1 hq _ _).mono
    exact hnear.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hY.le)
  have hlarge (j : ℤ) (hj : D*(N+1) < |(j : ℝ)|) :
      CellBound (m n) (z/beta n) (N*n) j (exp (-(a/2*|(j : ℝ)|)) * ((1+C+K)*Y)) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (4*C) (4*P/a))
      (show 0 ≤ (N : ℝ)+1 by positivity)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (4*C) (4*P/a))
      (show 0 ≤ (N : ℝ)+1 by positivity)
    have h3 := h2.trans hj.le
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm _ a] at h3
    apply (hfar hn.1 N hN j (h1.trans_lt hj)).mono
    exact absorb_tail (by positivity) hP.le hK.le hc.le h3 hu hl
  rw [h]
  apply le_trans (hS hn.1 hq (mul_pos hnN hn') h1
    (show 0 < (1+C+K)*Y by positivity) hsmall hlarge)
  unfold slabLogMGF
  rw [show L * ((N : ℝ)+1) * ((1+C+K)*Y) = L * (1+C+K) * (N+1) * Y by ring,
    log_mul (by positivity) hY.ne']

theorem finite_pressure (hg : BetaGrowth) (hx : Crossing m) (hr : RangeControl m) :
    FinitePressure := by
  intro z hz
  obtain ⟨B,hB,hcomp⟩ := pressure_comparison hg hx hr hz
  obtain ⟨Q,hQ⟩ := hg.bounded_pressure hz.le
  let D := |Q| + |log B|
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨1 + 2*D,by positivity,?_⟩
  filter_upwards [hcomp,hQ] with n hn hq
  intro T hT
  have h1 : 1 ≤ T := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hT
  have hN : 1 ≤ T-1 := by rw [le_tsub_iff_right h1]; norm_num; exact hT
  have ht := NNReal.coe_pos.mpr (zero_lt_one.trans_le h1)
  have he := hn (T-1) hN
  rw [tsub_add_cancel_of_le h1,← NNReal.coe_one,← NNReal.coe_add,tsub_add_cancel_of_le h1,
    NNReal.coe_sub h1,NNReal.coe_one,log_mul hB.ne' ht.ne'] at he
  have hl : 1 ≤ 2 * log (2*T) := by
    have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ 2*T by
      linarith [show (1 : ℝ) ≤ T by exact_mod_cast h1])
    have hi := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hi
    linarith
  have hlog := log_le_log ht (by linarith : (T : ℝ) ≤ 2*T)
  have hu := mul_le_mul_of_nonneg_left hl hD
  have hd : Q + log B ≤ D := add_le_add (le_abs_self _) (le_abs_self _)
  linarith

theorem finite_pressure_estimate (hg : BetaGrowth) (hx : Crossing m)
    (hr : RangeControl m) (hz : 0 < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ≥0 in atTop, ∀ T : ℝ≥0, 2 ≤ T →
      0 ≤ T * normalizedPressure z n - slabLogMGF z T n ∧
      T * normalizedPressure z n - slabLogMGF z T n ≤ C * log (2*T) := by
  obtain ⟨C,hC,he⟩ := finite_pressure hg hx hr z hz
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n h hn
  intro T hT
  exact ⟨sub_nonneg.mpr (slabLogMGF_le hz.le (lt_of_lt_of_le (by norm_num) hT) hn),h T hT⟩

end Calibration

end
end KPZ
